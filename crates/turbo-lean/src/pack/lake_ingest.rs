//! Ingest Lake artifacts (archive, `LAKE_CACHE_DIR`, or `outputs.jsonl` `.ltar`) via adopt-only replay.
use crate::{db::TurboStore, module_builder::lake_hash_bytes};
use anyhow::{Context, Result};
use std::{collections::HashMap, fs::{self, File}, io::{self, BufRead, BufReader, Read, Seek, Write}, path::{Component, Path, PathBuf}, process::{Child, Command, Stdio}, time::Instant};
const MAX_TAR_BYTES: u64 = 16 * 1024 * 1024 * 1024;
const ART_EXTS: [&str; 7] = [".olean", ".olean.server", ".olean.private", ".ilean", ".ir", ".ir.sig", ".c"];
#[derive(Debug, Clone)]
pub struct IngestOptions {
    pub targets: Vec<String>,
    pub project_dir: PathBuf,
    pub lake_cache: Option<PathBuf>, pub mappings: Option<PathBuf>, pub lake_archive: Option<PathBuf>,
    pub output: Option<PathBuf>, pub cone: Option<String>, pub delta_from: Option<PathBuf>, pub signing_key: Option<String>,
    pub portable_only: bool, pub allow_compile: bool, pub seed_shards: bool, pub pin_level: i64,
}
struct RmDir(PathBuf); impl Drop for RmDir { fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); } }
struct Reap(Option<Child>); impl Drop for Reap { fn drop(&mut self) { if let Some(mut c) = self.0.take() { let _ = c.kill(); let _ = c.wait(); } } }
fn no_sym(p: &Path) -> Result<()> { anyhow::ensure!(!fs::symlink_metadata(p).is_ok_and(|m| m.file_type().is_symlink()), "symlink rejected: {}", p.display()); Ok(()) }
fn ensure_no_symlink_ancestors(root: &Path, rel: &Path) -> Result<PathBuf> {
    no_sym(root)?; let mut cur = root.to_path_buf();
    for c in rel.components() { match c { Component::Normal(s) => cur.push(s), Component::CurDir => continue, _ => anyhow::bail!("unsafe path: {}", rel.display()) } no_sym(&cur)?; }
    Ok(cur)
}
fn write_atomic(path: &Path, bytes: &[u8]) -> Result<()> {
    no_sym(path)?; let parent = path.parent().context("missing parent dir")?; fs::create_dir_all(parent)?;
    let tmp = parent.join(format!(".tl_ing_{}_{}", std::process::id(), super::archive::next_tmp_id()));
    let r = fs::write(&tmp, bytes).and_then(|()| fs::rename(&tmp, path)); if r.is_err() { let _ = fs::remove_file(&tmp); } Ok(r?)
}
fn is_art(p: &Path) -> bool { p.file_name().and_then(|n| n.to_str()).is_some_and(|s| ART_EXTS.iter().any(|e| s.ends_with(e))) }
fn hash_path(p: &Path) -> Result<PathBuf> { let mut n = p.file_name().context("missing name")?.to_os_string(); n.push(".hash"); Ok(p.with_file_name(n)) }
fn lake_hex(b: &[u8]) -> String { format!("{:016x}", lake_hash_bytes(b)) }
fn safe_leaf(s: &str) -> bool { !s.is_empty() && s != "." && s != ".." && s.is_ascii() && !s.contains(['/', '\\', '\0']) }
fn hex16(s: &str) -> bool { s.len() == 16 && s.bytes().all(|b| b.is_ascii_hexdigit()) }
fn check_file(p: &Path, lbl: &str) -> Result<()> { anyhow::ensure!(fs::symlink_metadata(p).with_context(|| format!("missing {lbl}: {}", p.display()))?.file_type().is_file(), "{lbl} must be regular non-symlink file: {}", p.display()); Ok(()) }
fn cstr(b: &[u8]) -> Result<String> { Ok(std::str::from_utf8(&b[..b.iter().position(|&x| x == 0).unwrap_or(b.len())]).context("non-UTF-8 tar field")?.into()) }
fn clean_tar_rel(raw: &str) -> Result<Option<PathBuf>> {
    anyhow::ensure!(!raw.contains(['\0', '\\']) && !raw.starts_with('/'), "unsafe tar path: {raw:?}");
    let mut s = raw; while let Some(r) = s.strip_prefix("./") { s = r; }
    if let Some(r) = s.strip_prefix(".lake/build/") { s = r; }
    if s.is_empty() || s == "." || s == ".lake/build" { return Ok(None); }
    let mut out = PathBuf::new();
    for c in Path::new(s).components() { match c { Component::Normal(p) => out.push(p), Component::CurDir => continue, _ => anyhow::bail!("unsafe tar path: {raw:?}") } }
    // Lake packs the entire build tree. Ignore bin only after validating every component.
    match out.components().next().and_then(|c| c.as_os_str().to_str()) { None | Some("bin") => Ok(None), Some("lib" | "ir") => Ok(Some(out)), _ => anyhow::bail!("tar entry outside lib/ or ir/: {raw:?}") }
}

fn unpack_lake_archive(canon_dir: &Path, archive: &Path) -> Result<(usize, usize)> {
    check_file(archive, "lake archive")?;
    let (mut file, mut magic) = (File::open(archive)?, [0u8; 4]);
    let n = file.read(&mut magic)?; file.rewind()?;
    let (mut r, mut child): (Box<dyn Read>, Reap) = match &magic[..n] {
        [0x1f, 0x8b, ..] => { let mut ch = crate::trusted_tools::system_command("gzip")?.arg("-dc").stdin(Stdio::from(file)).stdout(Stdio::piped()).stderr(Stdio::null()).spawn().context("spawn gzip -dc")?; (Box::new(ch.stdout.take().context("missing gzip stdout")?), Reap(Some(ch))) }
        [0x28, 0xb5, 0x2f, 0xfd] => (Box::new(zstd::stream::read::Decoder::new(file)?), Reap(None)),
        _ => (Box::new(file), Reap(None)),
    };
    let (mut hdr, mut total, mut files, mut mods) = ([0u8; 512], 0u64, 0usize, 0usize);
    let (mut pax_path, mut pax_size, mut gnu_name) = (None::<String>, None::<u64>, None::<String>);
    let (mut art_h, mut tar_h) = (HashMap::<PathBuf, String>::new(), HashMap::<PathBuf, String>::new());
    loop {
        let mut got = 0;
        while got < 512 { match r.read(&mut hdr[got..])? { 0 if got == 0 => break, 0 => anyhow::bail!("truncated tar header"), k => got += k } }
        if got == 0 || hdr.iter().all(|&b| b == 0) { break; }
        let tf = hdr[156]; anyhow::ensure!(matches!(tf, 0 | b'0' | b'5' | b'x' | b'L'), "unsupported tar typeflag {tf:#x}");
        let sz_s = cstr(&hdr[124..136])?;
        let hdr_sz = if sz_s.trim().is_empty() { 0 } else { u64::from_str_radix(sz_s.trim(), 8).context("bad tar octal")? };
        let size = if matches!(tf, b'x' | b'L') { hdr_sz } else { pax_size.take().unwrap_or(hdr_sz) };
        total = total.checked_add(size).context("archive size overflow")?; anyhow::ensure!(total <= MAX_TAR_BYTES, "lake archive exceeds 16 GiB cap");
        let mut data = Vec::with_capacity(usize::try_from(size.min(1024 * 1024)).unwrap_or(0));
        (&mut r).take(size).read_to_end(&mut data).context("reading tar entry")?;
        anyhow::ensure!(data.len() as u64 == size, "truncated tar entry");
        let pad = (512 - (size % 512)) % 512; if pad > 0 { r.read_exact(&mut [0u8; 512][..pad as usize]).context("truncated tar padding")?; }
        if tf == b'x' {
            let mut i = 0; while i < data.len() {
                let sp = data[i..].iter().position(|&b| b == b' ').context("bad pax record")? + i;
                let len: usize = std::str::from_utf8(&data[i..sp])?.parse()?; anyhow::ensure!(len > sp - i && i + len <= data.len() && data[i + len - 1] == b'\n', "bad pax len");
                if let Some((k, v)) = std::str::from_utf8(&data[sp + 1..i + len - 1])?.split_once('=') { if k == "path" { pax_path = Some(v.into()); } else if k == "size" { pax_size = Some(v.parse()?); } }
                i += len;
            } continue;
        }
        if tf == b'L' { gnu_name = Some(cstr(&data)?); continue; }
        let (base, pfx) = (cstr(&hdr[..100])?, if &hdr[257..262] == b"ustar" { cstr(&hdr[345..500])? } else { String::new() });
        let (pp, gn) = (pax_path.take(), gnu_name.take());
        let name = pp.or(gn).unwrap_or_else(|| if pfx.is_empty() { base } else { format!("{pfx}/{base}") });
        let Some(rel) = clean_tar_rel(&name)? else { continue };
        let dest = ensure_no_symlink_ancestors(canon_dir, &Path::new(".lake/build").join(rel))?;
        if tf == b'5' { fs::create_dir_all(&dest)?; continue; }
        write_atomic(&dest, &data)?;
        if dest.extension().is_some_and(|e| e == "hash") {
            let h = std::str::from_utf8(&data).context("non-UTF-8 .hash")?.trim().to_string();
            if let Some(exp) = art_h.get(&dest) { anyhow::ensure!(exp.eq_ignore_ascii_case(&h), "hash mismatch: {}", dest.display()); }
            tar_h.insert(dest, h);
        } else if is_art(&dest) {
            let (h, hp) = (lake_hex(&data), hash_path(&dest)?);
            match tar_h.get(&hp) { Some(t) => anyhow::ensure!(t.eq_ignore_ascii_case(&h), "hash mismatch: {}", dest.display()), None => write_atomic(&hp, h.as_bytes())? }
            art_h.insert(hp, h); files += 1; if dest.file_name().and_then(|s| s.to_str()).is_some_and(|s| s.ends_with(".olean")) { mods += 1; }
        }
    }
    io::copy(&mut r, &mut io::sink())?; drop(r);
    if let Some(mut c) = child.0.take() { anyhow::ensure!(c.wait()?.success(), "gzip -dc failed on {}", archive.display()); }
    Ok((mods, files))
}

fn load_ltar_map(cache_dir: &Path, explicit: Option<&Path>) -> Result<HashMap<String, String>> {
    let p = match explicit { Some(p) => { check_file(p, "mappings")?; p.to_path_buf() } None => { let p = cache_dir.join("outputs.jsonl"); if !p.exists() { return Ok(HashMap::new()); } check_file(&p, "outputs.jsonl")?; p } };
    let mut map = HashMap::new();
    for (i, line) in BufReader::new(File::open(&p)?).lines().enumerate() {
        let l = line?; let t = l.trim();
        if t.is_empty() || (i == 0 && t.starts_with('"') && serde_json::from_str::<String>(t).is_ok()) { continue; }
        let v: serde_json::Value = serde_json::from_str(t).with_context(|| format!("bad jsonl line {}", i + 1))?;
        let (h, f) = match &v { serde_json::Value::Array(a) if a.len() >= 2 => (a[0].as_str(), a[1].as_str()), serde_json::Value::Object(o) => (o.get("i").and_then(|x| x.as_str()), o.get("o").and_then(|x| x.as_str())), _ => (None, None) };
        let (h, f) = (h.context("missing depHash")?, f.context("missing ltar filename")?);
        anyhow::ensure!(hex16(h) && safe_leaf(f) && f.ends_with(".ltar"), "invalid mapping ({h:?}, {f:?})");
        map.insert(h.to_ascii_lowercase(), f.into());
    }
    Ok(map)
}
fn unpack_ltar(leantar: &Path, ltar: &Path, dep_h: &str, ld: &Path, id: &Path, stem: &str) -> Result<usize> {
    check_file(ltar, "ltar")?; let mut magic = [0u8; 4]; File::open(ltar)?.read_exact(&mut magic)?;
    anyhow::ensure!(&magic == b"LTR4", "invalid ltar header: {}", ltar.display());
    let (pid, seq) = (std::process::id(), super::archive::next_tmp_id());
    let (tl, ti) = (RmDir(ld.join(format!(".tl_l_{pid}_{seq}"))), RmDir(id.join(format!(".tl_i_{pid}_{seq}"))));
    fs::create_dir_all(&tl.0)?; fs::create_dir_all(&ti.0)?;
    let mut ch = Command::new(leantar).args(["-x", "-f", "-j", "-"]).stdin(Stdio::piped()).stdout(Stdio::null()).stderr(Stdio::piped()).spawn()?;
    ch.stdin.take().context("missing leantar stdin")?.write_all(serde_json::json!([{"file": ltar, "base": [&tl.0, &ti.0], "hash": dep_h}]).to_string().as_bytes())?;
    let out = ch.wait_with_output()?; anyhow::ensure!(out.status.success(), "leantar failed on {}: {}", ltar.display(), String::from_utf8_lossy(&out.stderr));
    let mut files = 0usize;
    for (sd, dd) in [(&tl.0, ld), (&ti.0, id)] {
        for e in fs::read_dir(sd)? {
            let e = e?; anyhow::ensure!(e.file_type()?.is_file(), "non-regular ltar entry: {}", e.path().display());
            let name = e.file_name().into_string().map_err(|_| anyhow::anyhow!("non-UTF-8 ltar entry"))?;
            let rest = name.strip_prefix(stem).with_context(|| format!("foreign ltar entry {name}"))?;
            let base = rest.strip_suffix(".hash").unwrap_or(rest);
            anyhow::ensure!(base == ".trace" || ART_EXTS.contains(&base), "bad ltar suffix {name}");
            if rest.ends_with(".hash") { continue; }
            let dst = dd.join(&name); no_sym(&dst)?; fs::rename(e.path(), &dst)?;
            if is_art(&dst) { write_atomic(&hash_path(&dst)?, lake_hex(&fs::read(&dst)?).as_bytes())?; files += 1; }
        }
    }
    Ok(files)
}
fn unpack_raw(cache_dir: &Path, jp: &Path, dep_h: &str, ld: &Path, id: &Path, stem: &str, olean_path: &Path) -> Result<usize> {
    let raw: serde_json::Value = serde_json::from_slice(&fs::read(jp)?)?;
    let outputs = raw.get("data").unwrap_or(&raw);
    let obj = outputs.as_object().context("outputs json must be object")?;
    let cp = |f: &str, dst: PathBuf| -> Result<()> {
        anyhow::ensure!(safe_leaf(f), "unsafe artifact {f:?}");
        let src = cache_dir.join("artifacts").join(f); check_file(&src, "cache artifact")?;
        let b = fs::read(&src)?; write_atomic(&dst, &b)?; write_atomic(&hash_path(&dst)?, lake_hex(&b).as_bytes())
    };
    let (mut files, mut saw_olean) = (0usize, false);
    for v in obj.get("o").and_then(|v| v.as_array()).into_iter().flatten() {
        let f = v.as_str().context("non-string o entry")?;
        let suf = [".olean.server", ".olean.private", ".olean"].into_iter().find(|s| f.ends_with(s)).with_context(|| format!("bad olean suffix {f}"))?;
        saw_olean |= suf == ".olean"; cp(f, ld.join(format!("{stem}{suf}")))?; files += 1;
    }
    anyhow::ensure!(saw_olean, "cache output {} missing .olean", jp.display());
    for (k, suf, dir) in [("i", ".ilean", ld), ("r", ".ir", ld), ("rs", ".ir.sig", ld), ("c", ".c", id)] {
        if let Some(f) = obj.get(k).and_then(|v| v.as_str()).filter(|s| !s.is_empty()) { cp(f, dir.join(format!("{stem}{suf}")))?; files += 1; }
    }
    write_atomic(&olean_path.with_extension("trace"), &serde_json::to_vec(&serde_json::json!({"schemaVersion": "2025-09-10", "depHash": dep_h, "outputs": outputs}))?)?;
    Ok(files)
}
fn unpack_lake_cache(canon_dir: &Path, cache_dir: &Path, mappings: Option<&Path>, targets: &[String], allow_compile: bool) -> Result<(usize, usize)> {
    anyhow::ensure!(fs::symlink_metadata(cache_dir).is_ok_and(|m| m.file_type().is_dir()), "--lake-cache must be non-symlink dir: {}", cache_dir.display());
    let (ltar_map, mut raw_map, out_dir) = (load_ltar_map(cache_dir, mappings)?, HashMap::new(), cache_dir.join("outputs"));
    if fs::symlink_metadata(&out_dir).is_ok_and(|m| m.file_type().is_dir()) {
        for e in walkdir::WalkDir::new(&out_dir).follow_links(false).into_iter().filter_map(Result::ok).filter(|e| e.file_type().is_file() && e.path().extension().is_some_and(|x| x == "json")) {
            if let Some(st) = e.path().file_stem().and_then(|s| s.to_str()).filter(|s| hex16(s)) { raw_map.insert(st.to_ascii_lowercase(), e.into_path()); }
        }
    }
    let cfg = crate::module_builder::resolve_output_config(canon_dir, false, targets)?;
    let (_, prep_t) = crate::module_builder::resolve_requested_exe_link_targets(&cfg, targets);
    let dag = crate::module_builder::build_module_dag_with_trust(&cfg, &prep_t, false)?;
    let leantar = cfg.lean_bin.parent().map(|p| p.join("leantar")).filter(|p| p.is_file()).unwrap_or_else(|| PathBuf::from("leantar"));
    let (mut exp_memo, mut mods, mut files) = (HashMap::new(), 0usize, 0usize);
    for mod_name in dag.waves.iter().flatten() {
        let node = &dag.nodes[mod_name];
        let cand = crate::module_builder::compute_module_candidate_lake_dep_hashes(&cfg, &dag, node, &mut exp_memo)?;
        let (ld, id) = (node.olean_path.parent().context("missing lib dir")?, node.c_path.parent().context("missing ir dir")?);
        let stem = node.olean_path.file_stem().and_then(|s| s.to_str()).context("missing stem")?;
        for d in [ld, id] { if let Ok(r) = d.strip_prefix(&node.pkg_root) { ensure_no_symlink_ancestors(&node.pkg_root, r)?; } fs::create_dir_all(d)?; }
        if let Some((h, f)) = cand.iter().find_map(|h| ltar_map.get(&h.to_ascii_lowercase()).map(|f| (h, f))) {
            let p = cache_dir.join(f); let ltar = if p.exists() { p } else { cache_dir.join("artifacts").join(f) };
            files += unpack_ltar(&leantar, &ltar, h, ld, id, stem)?; mods += 1;
        } else if let Some((h, jp)) = cand.iter().find_map(|h| raw_map.get(&h.to_ascii_lowercase()).map(|p| (h, p))) {
            files += unpack_raw(cache_dir, jp, h, ld, id, stem, &node.olean_path)?; mods += 1;
        } else if !fs::symlink_metadata(&node.olean_path).is_ok_and(|m| m.file_type().is_file()) && !allow_compile { anyhow::bail!("cache miss for {mod_name} (candidate depHashes: {cand:?})"); }
    }
    Ok((mods, files))
}
pub fn run_ingest_command(store: &mut TurboStore, json_output: bool, opts: IngestOptions) -> Result<()> {
    let t0 = Instant::now();
    anyhow::ensure!(!(opts.lake_cache.is_some() && opts.lake_archive.is_some()), "pass at most one of --lake-cache or --lake-archive");
    anyhow::ensure!(opts.mappings.is_none() || opts.lake_cache.is_some(), "--mappings requires --lake-cache");
    let canon_dir = opts.project_dir.canonicalize().with_context(|| format!("invalid --project-dir {}", opts.project_dir.display()))?;
    anyhow::ensure!(crate::lake_build::has_lake_config(&canon_dir), "no lakefile found in {}", canon_dir.display());
    let (source_kind, unpacked_modules, unpacked_files) = match (&opts.lake_archive, &opts.lake_cache) {
        (Some(a), _) => { let (m, f) = unpack_lake_archive(&canon_dir, a)?; ("lake_archive", m, f) }
        (_, Some(c)) => { let (m, f) = unpack_lake_cache(&canon_dir, c, opts.mappings.as_deref(), &opts.targets, opts.allow_compile)?; ("lake_cache", m, f) }
        _ => ("lake_build", 0, 0),
    };
    let _guard = crate::module_builder::enter_adopt_only_mode(!opts.allow_compile);
    let rep = crate::lake_build::run_build_for_ingest(store, opts.targets, canon_dir.clone(), opts.pin_level, opts.seed_shards)?; drop(_guard);
    if !opts.allow_compile { anyhow::ensure!(rep.as_ref().is_none_or(|r| r.modules_compiled == 0), "replay-only ingest compiled unexpected modules"); }
    let exp = if let Some(ref out) = opts.output {
        let (a, b, _, ab, d, _) = super::http_sync::export_pack_file_with_options(store, out, opts.portable_only, opts.signing_key.as_deref(), opts.cone.as_deref(), Some(&canon_dir), opts.delta_from.as_deref(), false)?;
        (Some(a), Some(b), Some(ab), Some(d))
    } else { (None, None, None, None) };
    let (m_total, m_replayed, m_cached, m_compiled) = rep.as_ref().map_or((0, 0, 0, 0), |r| (r.modules_total, r.modules_up_to_date_reused, r.modules_cached, r.modules_compiled));
    let elapsed_ms = t0.elapsed().as_millis() as u64;
    if json_output {
        println!("{}", serde_json::to_string_pretty(&serde_json::json!({
            "status": "ingested", "source_kind": source_kind, "unpacked_modules": unpacked_modules, "unpacked_files": unpacked_files,
            "audited": true, "audit_mode": "kernel_replay", "trust_domain": "trusted",
            "modules_total": m_total, "modules_replayed": m_replayed, "modules_cached": m_cached, "modules_compiled": m_compiled,
            "output": opts.output.as_ref().map(|p| p.display().to_string()),
            "exported_actions": exp.0, "exported_blobs": exp.1, "archive_bytes": exp.2, "attestation_digest": exp.3, "elapsed_ms": elapsed_ms,
        }))?);
    } else { println!("[turbo-lean] INGESTED ({source_kind}): unpacked={unpacked_modules}/{unpacked_files}, total={m_total}, replayed={m_replayed}, cached={m_cached}, compiled={m_compiled}, elapsed={elapsed_ms}ms"); }
    Ok(())
}
