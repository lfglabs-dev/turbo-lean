//! Immutable epoch packfiles (`W1-EPOCH` / `PR-D1`).
//!
//! `stage_blob_batch` routes untrusted, non-`.lake/build`/`.trace` blobs with no loose file to
//! reuse or repair into one staging packfile: sealing costs exactly `1 fdatasync(pack)` + atomic
//! `linkat` into `epochs/` + `1 fsync(dir)` — per epoch, never `syncfs` — and one batched SQLite
//! `write_tx` registers the `epoch_blobs` index. Index rows commit only after the pack bytes are
//! durable (crash => cache miss, never a false hit); `replay_unindexed_epochs` (via
//! `TurboStore::open`) re-indexes sealed-but-uncommitted packs, quarantines corrupt ones, and
//! unlinks unsealed staging leftovers.

use anyhow::Result;
use rusqlite::{params, Connection};
use std::ffi::CString;
use std::fs::{self, File};
use std::io::{Read, Seek, SeekFrom, Write};
use std::os::fd::AsRawFd;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use crate::db::{
    canonical_digest, c_store_leaf, durability_barrier, durability_barrier_data,
    is_regular_in_dir_nofollow, list_dir_entries_fd, next_staging_nanos, open_store_dir_fd,
    open_store_regular_nofollow, open_store_subdir_fd, open_unique_staging_file_at,
    unlink_in_store_subdir, unlinkat_in_dir, write_tx_deadline, TurboStore,
};

const EPOCH_PACK_MAGIC: &[u8; 8] = b"TLEP\x00\x00\x00\x01";
const EPOCH_TRAILER_MAGIC: &[u8; 8] = b"TLET\x00\x00\x00\x01";
const EPOCH_SEAL_BLOBS: usize = 64;
const EPOCH_SEAL_MAX_BLOBS: usize = 65536;
const EPOCH_SEAL_IDLE: Duration = Duration::from_millis(250);
pub(crate) const EPOCH_DRAIN_BUDGET: Duration = Duration::from_secs(2);
const EPOCH_ENTRY_BYTES: usize = 80; // hex hash + off + len
const EPOCH_FOOTER_BYTES: usize = 40; // body_len + blake3(body)
const EPOCH_BLOBS_DDL: &str = "CREATE TABLE IF NOT EXISTS epoch_blobs (blob_hash TEXT PRIMARY KEY, epoch_id INTEGER NOT NULL, off INTEGER NOT NULL, len INTEGER NOT NULL)";

pub(crate) struct EpochEntry { pub blob_hash: String, pub off: u64, pub len: u64 }

pub(crate) struct SealedEpoch { pub epoch_id: u64, pub entries: Vec<EpochEntry> }

/// Append-only staging pack for one epoch of CAS blobs; no barrier until [`EpochWriter::seal`].
/// Dropping an unsealed writer leaves its staging file for crash recovery to discard (zero
/// authority).
pub(crate) struct EpochWriter {
    store_root: PathBuf,
    pack: File,
    staging_leaf: CString,
    epoch_id: u64,
    idx: Vec<EpochEntry>,
    opened: Instant,
}

fn next_epoch_id() -> u64 {
    static SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    (next_staging_nanos() as u64).wrapping_add(SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed))
}

impl EpochWriter {
    pub(crate) fn create(store_root: &Path) -> Result<Self> {
        let staging_fd = open_store_subdir_fd(store_root, "staging", true)?;
        let (pack, staging_leaf) = open_unique_staging_file_at(staging_fd.as_raw_fd(), "epoch_pack", 0o600)?;
        let epoch_id = next_epoch_id();
        let mut w = Self { store_root: store_root.to_path_buf(), pack, staging_leaf, epoch_id, idx: Vec::new(), opened: Instant::now() };
        w.pack.write_all(&[EPOCH_PACK_MAGIC.as_slice(), &epoch_id.to_le_bytes()].concat())?;
        Ok(w)
    }

    /// Buffer `bytes` (BLAKE3 must equal `hash`); the seal is the epoch's only barrier.
    pub(crate) fn append(&mut self, hash: &str, bytes: &[u8]) -> Result<()> {
        anyhow::ensure!(canonical_digest(hash) && blake3::hash(bytes).to_hex().as_str() == hash, "Refusing to pack CAS blob {hash}: raw payload digest does not match supplied hash");
        let off = self.pack.stream_position()?;
        self.pack.write_all(bytes)?;
        self.idx.push(EpochEntry { blob_hash: hash.to_string(), off, len: bytes.len() as u64 });
        Ok(())
    }

    /// Seal trigger: the pack is full (`>= 64` blobs) or open past the 250 ms idle window.
    pub(crate) fn should_seal(&self) -> bool { self.idx.len() >= EPOCH_SEAL_BLOBS || self.opened.elapsed() >= EPOCH_SEAL_IDLE }

    pub(crate) fn is_empty(&self) -> bool { self.idx.is_empty() }

    /// Seal: `1 fdatasync(pack)` + atomic `linkat` into `epochs/` + `1 fsync(dir)`. Any failure
    /// rolls both names back so the epoch is left with zero authority.
    pub(crate) fn seal(mut self) -> Result<SealedEpoch> {
        let res = self.seal_inner();
        if res.is_err() { self.rollback(); }
        res
    }

    fn seal_inner(&mut self) -> Result<SealedEpoch> {
        self.write_trailer()?;
        durability_barrier_data(&self.pack)?;
        let (sfd, efd) = (open_store_subdir_fd(&self.store_root, "staging", false)?, open_store_subdir_fd(&self.store_root, "epochs", true)?);
        let final_leaf = c_store_leaf(&format!("{:016x}.tlepoch", self.epoch_id))?;
        if unsafe { libc::linkat(sfd.as_raw_fd(), self.staging_leaf.as_ptr(), efd.as_raw_fd(), final_leaf.as_ptr(), 0) } != 0 {
            return Err(std::io::Error::last_os_error().into());
        }
        if let Err(e) = durability_barrier(&efd) {
            let _ = unlinkat_in_dir(&efd, &final_leaf); // fail closed: no link survives
            return Err(e.into());
        }
        let _ = unlinkat_in_dir(&sfd, &self.staging_leaf);
        Ok(SealedEpoch { epoch_id: self.epoch_id, entries: std::mem::take(&mut self.idx) })
    }

    /// Trailer: `TLET` magic + epoch id + count + entries (hex hash, off, len) + blake3 sum.
    fn write_trailer(&mut self) -> Result<()> {
        let mut body = Vec::with_capacity(24 + EPOCH_ENTRY_BYTES * self.idx.len());
        body.extend_from_slice(EPOCH_TRAILER_MAGIC);
        body.extend_from_slice(&self.epoch_id.to_le_bytes());
        body.extend_from_slice(&(self.idx.len() as u64).to_le_bytes());
        for e in &self.idx {
            body.extend_from_slice(e.blob_hash.as_bytes());
            body.extend_from_slice(&e.off.to_le_bytes());
            body.extend_from_slice(&e.len.to_le_bytes());
        }
        let (sum, blen) = (blake3::hash(&body), body.len() as u64);
        body.extend_from_slice(&blen.to_le_bytes());
        body.extend_from_slice(sum.as_bytes());
        self.pack.write_all(&body)?;
        Ok(self.pack.flush()?)
    }

    fn rollback(&mut self) {
        if let Ok(fd) = open_store_dir_fd(&self.store_root, &self.store_root.join("staging"), false) { let _ = unlinkat_in_dir(&fd, &self.staging_leaf); }
        if let Ok(fd) = open_store_dir_fd(&self.store_root, &self.store_root.join("epochs"), false) { let _ = unlinkat_in_dir(&fd, &c_store_leaf(&format!("{:016x}.tlepoch", self.epoch_id)).unwrap_or_default()); }
    }
}

/// Parse a sealed epoch's trailer into `(epoch_id, entries)`; `None` (fail closed: quarantine,
/// never reader-visible) for any truncated, corrupt-magic or corrupt-checksum pack.
pub(crate) fn read_epoch_index(store_root: &Path, path: &Path) -> Option<(u64, Vec<EpochEntry>)> {
    let (mut f, meta) = open_store_regular_nofollow(store_root, path).ok()?;
    let size = meta.len() as usize;
    if size < 16 + 24 + EPOCH_ENTRY_BYTES + EPOCH_FOOTER_BYTES { return None; }
    let mut header = [0u8; 16]; f.read_exact(&mut header).ok()?; let header_epoch_id = u64::from_le_bytes(header[8..16].try_into().ok()?);
    if &header[..8] != EPOCH_PACK_MAGIC { return None; }
    f.seek(SeekFrom::Start((size - EPOCH_FOOTER_BYTES) as u64)).ok()?;
    let mut footer = [0u8; EPOCH_FOOTER_BYTES];
    f.read_exact(&mut footer).ok()?;
    let body_len = u64::from_le_bytes(footer[0..8].try_into().ok()?) as usize;
    if body_len < 24 || (body_len - 24) % EPOCH_ENTRY_BYTES != 0 { return None; }
    let n = (body_len - 24) / EPOCH_ENTRY_BYTES;
    let body_start = size.checked_sub(EPOCH_FOOTER_BYTES)?.checked_sub(body_len)?;
    if n == 0 || n > EPOCH_SEAL_MAX_BLOBS || body_start < 16 { return None; }
    f.seek(SeekFrom::Start(body_start as u64)).ok()?;
    let mut body = vec![0u8; body_len];
    f.read_exact(&mut body).ok()?;
    let sum: [u8; 32] = footer[8..].try_into().ok()?;
    let epoch_id = u64::from_le_bytes(body[8..16].try_into().ok()?);
    if header_epoch_id != epoch_id || &body[..8] != EPOCH_TRAILER_MAGIC || blake3::hash(&body).as_bytes() != &sum
        || u64::from_le_bytes(body[16..24].try_into().ok()?) as usize != n { return None; }
    let mut entries = Vec::with_capacity(n);
    for i in 0..n {
        let e = &body[24 + i * EPOCH_ENTRY_BYTES..24 + (i + 1) * EPOCH_ENTRY_BYTES];
        let hash = std::str::from_utf8(&e[..64]).ok()?.to_string();
        if !canonical_digest(&hash) { return None; }
        entries.push(EpochEntry { blob_hash: hash, off: u64::from_le_bytes(e[64..72].try_into().ok()?), len: u64::from_le_bytes(e[72..80].try_into().ok()?) });
    }
    Some((epoch_id, entries))
}

/// Read a blob digest-verified out of a sealed epoch pack (bounds `len` against corrupt rows;
/// zero-length blobs round-trip as `Some(vec![])` once their offset is read and hash verified).
pub(crate) fn read_blob_in_epoch(store_root: &Path, epoch_id: u64, hash: &str, off: u64, len: u64) -> Option<Vec<u8>> {
    if !canonical_digest(hash) || len > (256 << 20) { return None; }
    let (mut f, _) = open_store_regular_nofollow(store_root, &store_root.join("epochs").join(format!("{epoch_id:016x}.tlepoch"))).ok()?;
    f.seek(SeekFrom::Start(off)).ok()?;
    let mut buf = vec![0u8; len as usize];
    f.read_exact(&mut buf).ok()?;
    (blake3::hash(&buf).to_hex().as_str() == hash).then_some(buf)
}

/// Batched SQLite registration of one sealed epoch: the WAL is the only reader-visible authority.
/// A `deadline` caps the SQLite busy wait so a bounded drain never blocks past its budget.
pub(crate) fn register_sealed_epoch(conn: &Connection, se: &SealedEpoch, deadline: Option<Instant>) -> Result<()> {
    conn.execute_batch(EPOCH_BLOBS_DDL)?;
    let tx = write_tx_deadline(conn, deadline)?;
    {
        let mut ins = tx.prepare_cached("INSERT OR IGNORE INTO epoch_blobs (blob_hash, epoch_id, off, len) VALUES (?1, ?2, ?3, ?4)")?;
        for e in &se.entries { ins.execute(params![e.blob_hash, se.epoch_id as i64, e.off as i64, e.len as i64])?; }
    }
    Ok(tx.commit()?)
}

fn quarantine(epochs_dir: &Path, name: &str) { let _ = fs::rename(epochs_dir.join(name), epochs_dir.join(format!("{name}.quarantined"))); }

/// Startup recovery (`TurboStore::open` -> `replay_pending_deferred_packs`): re-index sealed
/// epochs the WAL never committed, quarantine corrupt ones, unlink stale unsealed staging packs.
pub(crate) fn replay_unindexed_epochs(store: &TurboStore) -> Result<()> {
    store.conn.execute_batch(EPOCH_BLOBS_DDL)?;
    sweep_stale_epoch_staging(&store.root)?;
    let epochs_dir = store.root.join("epochs");
    let Ok(efd) = open_store_dir_fd(&store.root, &epochs_dir, false) else { return Ok(()); };
    for (name, dt) in list_dir_entries_fd(&efd)? {
        let Some(name) = name.to_str().map(str::to_owned) else { continue };
        if !name.ends_with(".tlepoch") || !is_regular_in_dir_nofollow(&efd, &name, dt) { continue; }
        let Some(epoch_id) = name.strip_suffix(".tlepoch").and_then(|s| u64::from_str_radix(s, 16).ok()) else { quarantine(&epochs_dir, &name); continue; };
        let committed: bool = store.conn.query_row("SELECT EXISTS(SELECT 1 FROM epoch_blobs WHERE epoch_id = ?1)", params![epoch_id as i64], |r| r.get(0)).unwrap_or(true);
        if committed { continue; }
        match read_epoch_index(&store.root, &epochs_dir.join(&name)) {
            Some((trailer_id, entries)) if trailer_id == epoch_id => register_sealed_epoch(&store.conn, &SealedEpoch { epoch_id, entries }, None)?,
            _ => quarantine(&epochs_dir, &name),
        }
    }
    Ok(())
}

pub(crate) fn sweep_stale_epoch_staging(store_root: &Path) -> Result<()> {
    let staging = store_root.join("staging");
    let Ok(sfd) = open_store_dir_fd(store_root, &staging, false) else { return Ok(()); };
    for (name, dt) in list_dir_entries_fd(&sfd)? {
        let Some(name) = name.to_str() else { continue };
        if !name.starts_with("epoch_pack.") || !name.ends_with(".tmp") || !is_regular_in_dir_nofollow(&sfd, name, dt) { continue; }
        let stale = fs::metadata(staging.join(name)).ok().and_then(|m| m.modified().ok()).and_then(|t| t.elapsed().ok()).is_some_and(|e| e >= Duration::from_secs(60));
        if stale { unlink_in_store_subdir(store_root, "staging", name, false)?; }
    }
    Ok(())
}

/// Epoch staging packs still on disk after a drain — each one is an abandoned writer.
pub(crate) fn lingering_epoch_staging(store_root: &Path) -> usize {
    let Ok(sfd) = open_store_dir_fd(store_root, &store_root.join("staging"), false) else { return 0 };
    list_dir_entries_fd(&sfd).map(|es| es.iter().filter(|(n, _)| n.to_str().is_some_and(|s| s.starts_with("epoch_pack.") && s.ends_with(".tmp"))).count()).unwrap_or(0)
}

impl TurboStore {
    /// Route one blob into the open epoch pack (created on demand); no barrier is taken here.
    pub(crate) fn epoch_append(&self, hash: &str, bytes: &[u8]) -> Result<()> {
        let mut slot = self.epoch.borrow_mut();
        if slot.is_none() { *slot = Some(EpochWriter::create(&self.root)?); }
        slot.as_mut().expect("epoch writer present").append(hash, bytes)
    }

    /// Seal the open epoch when `pred` holds, returning it for post-commit registration.
    pub(crate) fn seal_epoch_if(&self, pred: impl FnOnce(&EpochWriter) -> bool) -> Result<Option<SealedEpoch>> {
        let mut slot = self.epoch.borrow_mut();
        if slot.as_ref().is_some_and(|w| pred(w)) { slot.take().map(|w| w.seal()).transpose() } else { Ok(None) }
    }

    /// Bounded writer drain: seal + register the open epoch within `deadline` (a lapsed or zero
    /// deadline, or an empty pack, aborts it) — the pack never outlives the store unaccounted.
    /// Returns `(sealed, aborted)`.
    pub(crate) fn drain_open_epoch(&self, deadline: Duration) -> (u64, u64) {
        let Some(w) = self.epoch.borrow_mut().take() else { return (0, 0) };
        let end = Instant::now().checked_add(deadline);
        if w.idx.is_empty() || end.is_none_or(|end| Instant::now() >= end) {
            if let Ok(fd) = open_store_dir_fd(&self.root, &self.root.join("staging"), false) { let _ = unlinkat_in_dir(&fd, &w.staging_leaf); }
            return (0, 1);
        }
        if w.seal().is_ok_and(|se| register_sealed_epoch(&self.conn, &se, end).is_ok()) { (1, 0) } else { (0, 1) }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::db::{clear_durability_recorder, set_durability_recorder, set_durability_recorder_with_fault};

    type Items = Vec<(String, Vec<u8>, String, String, u64)>;

    fn tmp_dir(tag: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!("turbo_lean_epoch_{tag}_{}", crate::pack::next_tmp_id()));
        let _ = fs::remove_dir_all(&dir);
        dir
    }

    fn items(n: usize, tag: &str, rel: &str) -> Items {
        (0..n).map(|i| { let b = format!("{tag}-{i}").into_bytes(); (String::new(), b.clone(), "olean".into(), format!("{rel}{i}"), b.len() as u64) }).collect()
    }

    fn epoch_rows(store: &TurboStore) -> usize {
        store.conn.query_row("SELECT count(*) FROM epoch_blobs", [], |r| r.get::<_, i64>(0)).unwrap() as usize
    }

    /// (a) epoch pack write + atomic commit + read-back parity through the committed index,
    /// including a zero-length blob (`len == 0` must round-trip out of the pack).
    #[test]
    fn test_epoch_pack_commit_and_read_back_parity() -> Result<()> {
        let dir = tmp_dir("parity");
        let mut store = TurboStore::open(Some(&dir))?;
        let mut its = items(8, "parity", "thm:parity");
        its.push((String::new(), Vec::new(), "olean".into(), "thm:parity-empty".to_string(), 0));
        assert_eq!(store.batch_store_immutable_blobs(&its, "local_unaudited", 0)?.len(), 9);
        assert_eq!(epoch_rows(&store), 9, "epoch index commits with the batch");
        for (h, b) in its.iter().map(|(_, b, ..)| (blake3::hash(b).to_hex().to_string(), b)) {
            assert_eq!(store.read_verified_blob(&h).as_deref(), Some(b.as_slice()));
        }
        Ok(())
    }

    /// (b) a 128-artifact batch collapses to exactly 2 barriers (1 fdatasync(pack) + 1 fsync(dir)).
    #[test]
    fn test_epoch_barriers_collapse_to_two_per_seal() -> Result<()> {
        let dir = tmp_dir("barriers");
        let mut store = TurboStore::open(Some(&dir))?;
        let log = std::sync::Arc::new(std::sync::Mutex::new(Vec::<String>::new()));
        set_durability_recorder(log.clone());
        store.batch_store_immutable_blobs(&items(128, "loose", ".lake/build/lib/M"), "local_unaudited", 0)?;
        let baseline = { let mut l = log.lock().unwrap(); let n = l.len(); l.clear(); n };
        store.batch_store_immutable_blobs(&items(128, "epoch", "thm:epoch"), "local_unaudited", 0)?;
        let evs = { let evs = std::mem::take(&mut *log.lock().unwrap()); clear_durability_recorder(); evs };
        assert!(baseline >= 256, "loose baseline must dominate: {baseline}");
        assert!(evs.len() == 2 && evs[0].starts_with("file:") && evs[1] == "dir:epochs", "one sealed epoch == 1 fdatasync(pack) + 1 fsync(dir): {evs:?}");
        Ok(())
    }

    /// (c) fail-closed recovery: fault-aborted, truncated, corrupt-magic and corrupt-checksum
    /// packs are never visible; a sealed-but-uncommitted pack re-indexes from its trailer.
    #[test]
    fn test_epoch_crash_recovery_fail_closed() -> Result<()> {
        let dir = tmp_dir("fault");
        let mut store = TurboStore::open(Some(&dir))?;
        set_durability_recorder_with_fault(std::sync::Arc::new(std::sync::Mutex::new(Vec::<String>::new())), Some("dir:epochs"));
        assert!(store.batch_store_immutable_blobs(&items(4, "fault", "thm:fault"), "local_unaudited", 0).is_err());
        clear_durability_recorder();
        drop(store);
        let store = TurboStore::open(Some(&dir))?;
        assert_eq!(epoch_rows(&store), 0, "uncommitted epoch has zero authority");
        assert!(store.root.join("staging").read_dir()?.next().is_none());
        let its = items(4, "fault", "thm:fault");
        assert!(its.iter().all(|(_, b, ..)| store.read_verified_blob(&blake3::hash(b).to_hex()).is_none()));
        for (tag, corrupt) in [("reindex", None), ("truncate", Some(0u8)), ("magic", Some(1)), ("checksum", Some(2)), ("header", Some(3)), ("bodylen", Some(4))] {
            let dir = tmp_dir(tag);
            let mut w = EpochWriter::create(&dir)?;
            let mut hs = Vec::new();
            for i in 0..3 {
                let b = format!("{tag}-payload-{i}").into_bytes();
                w.append(&blake3::hash(&b).to_hex().to_string(), &b)?;
                hs.push((blake3::hash(&b).to_hex().to_string(), b));
            }
            w.seal()?;
            if let Some(mode) = corrupt {
                let path = dir.join("epochs").join(fs::read_dir(dir.join("epochs"))?.next().unwrap()?.file_name());
                let mut bytes = fs::read(&path)?;
                match mode {
                    0 => bytes.truncate(bytes.len() - 10),
                    1 => { let pos = bytes.windows(8).rposition(|w| w == EPOCH_TRAILER_MAGIC.as_slice()).unwrap(); bytes[pos] ^= 0xFF; }
                    2 => { let n = bytes.len(); bytes[n - 1] ^= 0xFF; }
                    3 => bytes[0] ^= 0xFF, // corrupt the leading EPOCH_PACK_MAGIC + epoch_id header
                    _ => { let n = bytes.len() - EPOCH_FOOTER_BYTES; bytes[n..n + 8].copy_from_slice(&u64::MAX.to_le_bytes()); } // crafted huge body_len
                }
                fs::write(&path, bytes)?;
                if corrupt.is_some() { assert!(read_epoch_index(&dir, &path).is_none(), "corrupt pack fails closed"); }
            }
            let store = TurboStore::open(Some(&dir))?;
            if corrupt.is_none() {
                assert_eq!(epoch_rows(&store), 3, "sealed pack re-indexed at open");
                for (h, b) in &hs { assert_eq!(store.read_verified_blob(h).as_deref(), Some(b.as_slice())); }
            } else {
                assert_eq!(epoch_rows(&store), 0, "corrupt pack quarantined, never visible");
                assert!(hs.iter().all(|(h, _)| store.read_verified_blob(h).is_none()));
            }
        }
        // An unsealed staging leftover (crashed writer) is unlinked: zero authority.
        let dir = tmp_dir("staging");
        let mut w = EpochWriter::create(&dir)?;
        let b = b"unsealed".to_vec();
        w.append(&blake3::hash(&b).to_hex().to_string(), &b)?;
        drop(w);
        let leaf = fs::read_dir(dir.join("staging"))?.next().unwrap()?.path();
        fs::OpenOptions::new().append(true).open(&leaf)?.set_times(std::fs::FileTimes::new().set_modified(std::time::SystemTime::now() - Duration::from_secs(120)))?;
        let store = TurboStore::open(Some(&dir))?;
        assert!(store.root.join("staging").read_dir()?.next().is_none() && epoch_rows(&store) == 0);
        Ok(())
    }

    /// (d) bounded writer drain on shutdown: zero lost artifacts and zero lingering packs. A zero
    /// deadline aborts (no seal, no rows); a real budget seals + registers.
    #[test]
    fn test_epoch_drain_on_shutdown_zero_lingering() -> Result<()> {
        let dir = tmp_dir("drain");
        let store = TurboStore::open(Some(&dir))?;
        store.epoch_append(&blake3::hash(b"abort-me").to_hex().to_string(), b"abort-me")?;
        assert_eq!(store.drain_open_epoch(Duration::ZERO), (0, 1), "zero deadline aborts without sealing");
        let mut hs = Vec::new();
        for i in 0..10 {
            let b = format!("drain-{i}").into_bytes();
            store.epoch_append(&blake3::hash(&b).to_hex().to_string(), &b)?;
            hs.push((blake3::hash(&b).to_hex().to_string(), b));
        }
        drop(store); // bounded drain: seal + register within the 2s budget
        let store = TurboStore::open(Some(&dir))?;
        for (h, b) in &hs { assert_eq!(store.read_verified_blob(h).as_deref(), Some(b.as_slice()), "no lost artifacts"); }
        assert_eq!(epoch_rows(&store), 10, "drained epoch registered");
        assert_eq!(crate::server::drain_writers(&store, EPOCH_DRAIN_BUDGET), crate::server::DrainReport { sealed: 0, aborted: 0, lingering: 0 });
        drop(EpochWriter::create(&dir)?); // an abandoned staging pack must be reported as lingering
        assert_eq!(crate::server::drain_writers(&store, EPOCH_DRAIN_BUDGET).lingering, 1);
        Ok(())
    }
}
