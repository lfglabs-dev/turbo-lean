//! Machine-wide cross-worktree CPU/RAM resource lanes (`V4-MACHINE-LANES`).
//!
//! Coordinates concurrent `turbo-lean` builds sharing `TURBO_LEAN_HOME` via OS-kernel `flock`
//! locks under `<store_root>/lanes_v1/` (automatically released by the kernel on crash/exit):
//! - Each active build registers a `build-<k>` (`0..MAX_BUILDS`) slot and gets 1 guaranteed
//!   `Lane::Own` so no build can starve.
//! - Additional concurrent compilations acquire a shared `lane-<i>` up to the build's fair
//!   share `total_lanes.div_ceil(active_builds)` (refreshed every 500 ms), gated by ramp-aware
//!   available-memory admission (`LANE_RESERVE_MIB` decaying linearly over `RAMP_SECS`).
//! - Set `TURBO_LEAN_MACHINE_LANES=0` to disable cross-process lane coordination.

use std::fs::{self, File, OpenOptions};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::{Duration, Instant};

const MAX_BUILDS: usize = 64;
const BUILD_REFRESH_MS: u64 = 500;
const POLL_SLEEP_MS: u64 = 20;
const LANE_RESERVE_MIB: u64 = 1280;
const MARGIN_MIB: u64 = 1536;
const RAMP_SECS: f64 = 10.0;

pub(crate) fn machine_lanes_enabled() -> bool {
    std::env::var("TURBO_LEAN_MACHINE_LANES")
        .ok()
        .is_none_or(|v| v.trim() != "0")
}

pub(crate) struct MachineLanePool {
    dir: PathBuf,
    total_lanes: usize,
    _build_lock: Option<File>,
    own_in_use: AtomicBool,
    shared_held: AtomicUsize,
    state: Mutex<PoolState>,
}

struct PoolState {
    last_refresh: Instant,
    active_builds: usize,
    recent_starts: Vec<Instant>,
}

pub(crate) struct MachineLaneGuard<'a> {
    pool: &'a MachineLanePool,
    kind: LaneKind,
}

enum LaneKind {
    Own,
    Shared(File),
    #[cfg(not(unix))]
    Bypass,
}

impl Drop for MachineLaneGuard<'_> {
    fn drop(&mut self) {
        match &self.kind {
            LaneKind::Own => {
                self.pool.own_in_use.store(false, Ordering::SeqCst);
            }
            LaneKind::Shared(f) => {
                self.pool.shared_held.fetch_sub(1, Ordering::SeqCst);
                #[cfg(unix)]
                unsafe {
                    use std::os::unix::io::AsRawFd;
                    libc::flock(f.as_raw_fd(), libc::LOCK_UN);
                }
            }
            #[cfg(not(unix))]
            LaneKind::Bypass => {}
        }
    }
}

impl MachineLanePool {
    pub(crate) fn enter(store_root: &Path, total_lanes: usize) -> Option<Self> {
        if !machine_lanes_enabled() || total_lanes <= 1 {
            return None;
        }
        #[cfg(not(unix))]
        {
            let _ = store_root;
            return None;
        }
        #[cfg(unix)]
        {
            let dir = store_root.join("lanes_v1");
            if fs::create_dir_all(&dir).is_err() {
                return None;
            }
            let build_lock = try_claim_numbered_lock(&dir, "build", MAX_BUILDS);
            let active = count_active_builds(&dir).max(1);
            Some(Self {
                dir,
                total_lanes: total_lanes.max(1),
                _build_lock: build_lock,
                own_in_use: AtomicBool::new(false),
                shared_held: AtomicUsize::new(0),
                state: Mutex::new(PoolState {
                    last_refresh: Instant::now(),
                    active_builds: active,
                    recent_starts: Vec::new(),
                }),
            })
        }
    }

    /// Acquire a compilation lane. Returns `None` if `cancel` is set before a lane is granted,
    /// so callers MUST abort compilation rather than bypassing lane/RAM admission.
    pub(crate) fn acquire<'a>(&'a self, cancel: &AtomicBool) -> Option<MachineLaneGuard<'a>> {
        if cancel.load(Ordering::SeqCst) {
            return None;
        }
        // Every build gets 1 guaranteed `Lane::Own` (never starves, zero flock overhead).
        if self
            .own_in_use
            .compare_exchange(false, true, Ordering::SeqCst, Ordering::SeqCst)
            .is_ok()
        {
            return Some(MachineLaneGuard {
                pool: self,
                kind: LaneKind::Own,
            });
        }
        #[cfg(not(unix))]
        {
            let _ = cancel;
            return Some(MachineLaneGuard {
                pool: self,
                kind: LaneKind::Bypass,
            });
        }
        #[cfg(unix)]
        {
            while !cancel.load(Ordering::SeqCst) {
                if self
                    .own_in_use
                    .compare_exchange(false, true, Ordering::SeqCst, Ordering::SeqCst)
                    .is_ok()
                {
                    return Some(MachineLaneGuard {
                        pool: self,
                        kind: LaneKind::Own,
                    });
                }
                // Check fair share + ramp-aware RAM admission atomically under `state` and
                // optimistically reserve the slot before claiming the OS `flock`, rolling back
                // if all `lane-*` files are held by peer builds.
                let reserved = {
                    let mut st = self.state.lock().unwrap_or_else(|e| e.into_inner());
                    if st.last_refresh.elapsed() >= Duration::from_millis(BUILD_REFRESH_MS) {
                        st.active_builds = count_active_builds(&self.dir).max(1);
                        st.last_refresh = Instant::now();
                    }
                    let fair_share = self.total_lanes.div_ceil(st.active_builds).max(1);
                    let held_total = usize::from(self.own_in_use.load(Ordering::SeqCst))
                        + self.shared_held.load(Ordering::SeqCst);
                    if held_total < fair_share
                        && ram_admits(&mut st.recent_starts, available_memory_mib())
                    {
                        self.shared_held.fetch_add(1, Ordering::SeqCst);
                        st.recent_starts.push(Instant::now());
                        true
                    } else {
                        false
                    }
                };
                if reserved {
                    if let Some(f) = try_claim_numbered_lock(&self.dir, "lane", self.total_lanes) {
                        return Some(MachineLaneGuard {
                            pool: self,
                            kind: LaneKind::Shared(f),
                        });
                    }
                    // Peer builds hold all `lane-*` slots: roll back our optimistic reservation.
                    self.shared_held.fetch_sub(1, Ordering::SeqCst);
                    if let Ok(mut st) = self.state.lock() {
                        st.recent_starts.pop();
                    }
                }
                std::thread::sleep(Duration::from_millis(POLL_SLEEP_MS));
            }
            None
        }
    }
}

#[cfg(unix)]
fn open_lock_file(path: &Path) -> Option<File> {
    use std::os::unix::fs::OpenOptionsExt;
    OpenOptions::new()
        .create(true)
        .read(true)
        .write(true)
        .mode(0o600)
        .open(path)
        .ok()
}

#[cfg(unix)]
fn try_flock_ex_nb(file: &File) -> bool {
    use std::os::unix::io::AsRawFd;
    unsafe { libc::flock(file.as_raw_fd(), libc::LOCK_EX | libc::LOCK_NB) == 0 }
}

#[cfg(unix)]
fn try_claim_numbered_lock(dir: &Path, prefix: &str, max_slots: usize) -> Option<File> {
    for idx in 0..max_slots {
        let p = dir.join(format!("{prefix}-{idx}.lock"));
        if let Some(f) = open_lock_file(&p) {
            if try_flock_ex_nb(&f) {
                return Some(f);
            }
        }
    }
    None
}

#[cfg(unix)]
fn count_active_builds(dir: &Path) -> usize {
    use std::os::unix::io::AsRawFd;
    let mut active = 0usize;
    for idx in 0..MAX_BUILDS {
        let p = dir.join(format!("build-{idx}.lock"));
        if !p.exists() {
            continue;
        }
        if let Some(f) = open_lock_file(&p) {
            // Probe with `LOCK_SH | LOCK_NB`: concurrent probes never conflict with each
            // other, while a live build holding `LOCK_EX` causes `EWOULDBLOCK`.
            if unsafe { libc::flock(f.as_raw_fd(), libc::LOCK_SH | libc::LOCK_NB) == 0 } {
                unsafe {
                    libc::flock(f.as_raw_fd(), libc::LOCK_UN);
                }
            } else {
                active += 1;
            }
        }
    }
    active
}

/// Linearly decaying ramp-aware RAM admission (adopted from `slean`'s `machine_lanes.rs`).
pub(crate) fn ram_admits(recent_starts: &mut Vec<Instant>, avail_mib: Option<u64>) -> bool {
    let now = Instant::now();
    recent_starts.retain(|t| now.duration_since(*t).as_secs_f64() < RAMP_SECS);
    let Some(avail) = avail_mib else {
        return true;
    };
    let pending_reserve: u64 = recent_starts
        .iter()
        .map(|t| {
            let frac = (1.0 - now.duration_since(*t).as_secs_f64() / RAMP_SECS).clamp(0.0, 1.0);
            (LANE_RESERVE_MIB as f64 * frac) as u64
        })
        .sum();
    avail.saturating_sub(pending_reserve) >= LANE_RESERVE_MIB + MARGIN_MIB
}

fn available_memory_mib() -> Option<u64> {
    let proc_avail = fs::read_to_string("/proc/meminfo").ok().and_then(|s| {
        s.lines().find_map(|ln| {
            let rest = ln.strip_prefix("MemAvailable:")?;
            let kib: u64 = rest.split_whitespace().next()?.parse().ok()?;
            Some(kib / 1024)
        })
    });
    // Use hierarchical cgroup v2 remaining headroom (`max - current`), not static budget cap.
    let cg_rem = crate::shm_cache::cgroup_hierarchical_memory_remaining_mb();
    match (proc_avail, cg_rem) {
        (Some(a), Some(c)) => Some(a.min(c)),
        (Some(a), None) => Some(a),
        (None, Some(c)) => Some(c),
        (None, None) => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ram_admits_decays_pending_reserve_and_enforces_margin() {
        let mut starts = vec![Instant::now(), Instant::now()];
        // 2 recent starts reserve ~2560 MiB; need +1280 + 1536 = 5376 MiB to admit.
        assert!(!ram_admits(&mut starts, Some(4000)));
        assert!(ram_admits(&mut starts, Some(6000)));
        assert!(ram_admits(&mut starts, None));
    }

    #[cfg(unix)]
    #[test]
    fn machine_lane_pool_fair_share_and_own_lane_guarantee() {
        let dir = std::env::temp_dir().join(format!(
            "tl-machine-lanes-{}-{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        fs::create_dir_all(&dir).unwrap();
        let p1 = MachineLanePool::enter(&dir, 4).expect("pool1");
        let p2 = MachineLanePool::enter(&dir, 4).expect("pool2");
        assert_eq!(count_active_builds(&dir.join("lanes_v1")), 2);
        let cancel = AtomicBool::new(false);
        let g1_own = p1.acquire(&cancel).expect("own1");
        let g2_own = p2.acquire(&cancel).expect("own2");
        assert!(matches!(g1_own.kind, LaneKind::Own));
        assert!(matches!(g2_own.kind, LaneKind::Own));
        // Each pool can acquire 1 shared lane (fair share = 4 / 2 = 2 total per build).
        let g1_sh = p1.acquire(&cancel).expect("shared1");
        let g2_sh = p2.acquire(&cancel).expect("shared2");
        assert!(matches!(g1_sh.kind, LaneKind::Shared(_)));
        assert!(matches!(g2_sh.kind, LaneKind::Shared(_)));
        // Cancelled acquire returns `None` immediately (never bypasses admission).
        let cancel_on = AtomicBool::new(true);
        assert!(p1.acquire(&cancel_on).is_none());
        drop(g1_sh);
        drop(g2_sh);
        drop(g1_own);
        drop(g2_own);
        drop(p1);
        drop(p2);
        assert_eq!(count_active_builds(&dir.join("lanes_v1")), 0);
        let _ = fs::remove_dir_all(&dir);
    }
}
