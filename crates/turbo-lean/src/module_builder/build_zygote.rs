//! W2-BUILD-ZYGOTE Phase 2: exact-header quiescent Copy-on-Write build parents.
//!
//! Modules whose parsed headers are byte-exact across a group (same `import_specs`, same
//! effective Lean options, same package) share one `turbo_zygote --build-module` parent: it
//! imports the header's dependency cone once (permanently quiesced, task manager finalized
//! pre-fork), then forks one CoW elaboration child per request while answering
//! `{"spawned":true,"pid":…}` in under a millisecond — so every compile worker forks and
//! elaborates in parallel (F1). Children replicate the stock `lean <src> --json -o/-i --setup`
//! pipeline against the inherited environment and write their reply atomically (tmp+rename) to a
//! per-module reply path. The host keeps every existing verification gate (sorry warning
//! rejection, C-ABI artifact-set gate, staging, publish) unchanged: a CoW hit only replaces the
//! stock `run_command_with_timeout` step, and any refusal (kill-switch, untrusted, `needs_c`/
//! dynlibs, thread-shaping CLI args, missing dep artifacts, parent handshake error, non-`ok`
//! reply) fails closed to stock `lean` for that module — and for every later module of the group
//! once a parent is deemed dead; a crashed or hung child fails closed only its own module.
use serde_json::{json, Value};
use std::collections::{HashMap, HashSet}; use std::fs; use std::time::Duration;
use std::io::{BufRead, Write}; use std::os::unix::process::CommandExt; use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering}; use std::sync::{Arc, Mutex};
use super::dag::{compose_flat_filtered_args_with_options, effective_lean_args_digest, filter_allowed_lean_args, ModuleDag, ModuleNode, ProjectConfig};

/// `TURBO_LEAN_BUILD_ZYGOTE=0` forces the stock subprocess path; unset/any other value enables
/// CoW parents (Linux only). `TURBO_LEAN_BUILD_ZYGOTE_STATS=1` prints a hit/fallback tally at
/// pool drop (paired A/B benchmarks read it from stderr).
pub(crate) const BUILD_ZYGOTE_KILL_SWITCH_ENV: &str = "TURBO_LEAN_BUILD_ZYGOTE";
pub(crate) const BUILD_ZYGOTE_PERSIST_ENV: &str = "TURBO_LEAN_BUILD_ZYGOTE_PERSIST";
const STATS_ENV: &str = "TURBO_LEAN_BUILD_ZYGOTE_STATS";
pub(crate) static BUILD_ZYGOTE_HITS: AtomicU64 = AtomicU64::new(0);
pub(crate) static BUILD_ZYGOTE_BROKER_REUSED: AtomicU64 = AtomicU64::new(0);
pub(crate) static BUILD_ZYGOTE_FALLBACKS: AtomicU64 = AtomicU64::new(0);

fn persistent_pool_enabled() -> bool {
    cfg!(target_os = "linux")
        && std::env::var(BUILD_ZYGOTE_PERSIST_ENV)
            .is_ok_and(|v| matches!(v.trim(), "1" | "true" | "yes"))
}

struct Parent { child: Child, stdin: ChildStdin, stdout: std::io::BufReader<ChildStdout> }
struct GroupState {
    key: String,
    boot_dir: Option<PathBuf>,
    pkg_root: PathBuf,
    boot_json_template: String,
    setup_json: Option<String>,
    parent: Mutex<Option<Parent>>,
    dead: AtomicBool,
}
pub(crate) struct BuildZygotePool {
    groups: Mutex<HashMap<String, Arc<GroupState>>>,
    excluded_mods: HashSet<String>,
    store_root: PathBuf,
    persist_socket: Option<PathBuf>,
}

/// Group key + the exact effective CLI args a stock `lean` run would receive. `None` marks a
/// module CoW can never serve: C backend, dynlib/plugin loads, CLI args the child's allowlisted
/// `-D` re-application would drop, or thread-shaping args (`-j`/`--threads=`/`--tstack=`): the
/// child elaborates `encodedArgs`, not argv, and `applyEncodedLeanArgs` validates but ignores
/// those three, so the host's own `lean_threads` request field must be the sole source of the
/// child's task-manager size — any such arg fails closed to stock `lean` (F2).
fn group_key_and_args(node: &ModuleNode) -> Option<(String, Vec<String>)> {
    if node.needs_c || node.needs_dynlib || node.precompile_modules { return None; }
    if node.weak_args.iter().chain(&node.strong_args).any(|a| a.starts_with("-j") || a.starts_with("--threads=") || a.starts_with("--tstack=")) { return None; }
    let raw_ct = node.weak_args.len() + node.strong_args.len();
    if filter_allowed_lean_args(node.weak_args.iter().chain(&node.strong_args)).len() != raw_ct { return None; }
    let composed = compose_flat_filtered_args_with_options(&node.weak_args, &node.strong_args, &node.lean_options);
    let mut h = blake3::Hasher::new(); h.update(b"build-zygote-v1:");
    // Header flags enter the digest as raw bytes: `is_exported`/`is_meta`/`import_all` + `is_module`
    // separate otherwise-identical import lists, and the effective-args digest folds in options.
    for i in &node.import_specs { h.update(i.module.as_bytes()); h.update(&[u8::from(i.is_exported), u8::from(i.is_meta), u8::from(i.import_all)]); }
    h.update(&[u8::from(node.is_module)]); h.update(node.pkg_name.as_bytes()); h.update(node.pkg_root.to_string_lossy().as_bytes());
    h.update(effective_lean_args_digest(&composed).unwrap_or_default().as_bytes());
    Some((h.finalize().to_hex()[..24].to_string(), composed))
}

impl BuildZygotePool {
    /// Select exact-header CoW groups (≥ 2 DAG members, ≤ 4 groups, largest first) and write each
    /// group's boot JSON (imports + setup + encoded args) under
    /// `<pkg>/.lake/build/.turbo_build_zygote_<pid>_<key>/`; parents spawn lazily at first
    /// dispatch. `None` disables CoW wholesale (non-Linux, untrusted, kill-switch, no group).
    pub(crate) fn select(cfg: &ProjectConfig, dag: &ModuleDag, store_root: &Path) -> Option<BuildZygotePool> {
        if !cfg!(target_os = "linux") || cfg.is_untrusted
            || std::env::var(BUILD_ZYGOTE_KILL_SWITCH_ENV).is_ok_and(|v| v == "0") { return None; }
        // Lean 4's C++ runtime starts `lean::global_ev`'s background `lthread` holding
        // `global_ev.mutex` inside `epoll_wait` before `main()`; POSIX `fork()` does not clone
        // that thread, so any elaboration invoking `IO.Process` / `Std.Internal.UV` inside a
        // forked `ZygoteWorker` child deadlocks on `global_ev.mutex`. Exclude every module whose
        // elaboration may execute host effects while keeping pure exact-header siblings on CoW.
        let excluded_mods = super::compute_executed_elab_host_effect_modules(cfg, dag);
        let persist = persistent_pool_enabled();
        let mut members: HashMap<String, (usize, &ModuleNode, Vec<String>)> = HashMap::new();
        for node in dag.nodes.values() {
            if excluded_mods.contains(&node.module_name) { continue; }
            if let Some((k, args)) = group_key_and_args(node) { members.entry(k).or_insert((0, node, args)).0 += 1; }
        }
        let mut top: Vec<(String, usize)> = members
            .iter()
            .filter(|(_, (c, n, _))| {
                *c >= 2
                    || (persist
                        && (*c >= 1)
                        && (!n.external_olean_deps.is_empty() || n.direct_dag_deps.len() >= 4))
            })
            .map(|(k, (c, _, _))| (k.clone(), *c))
            .collect();
        top.sort_by(|a, b| b.1.cmp(&a.1));
        if !persist {
            top.truncate(4);
        }
        let pid = std::process::id();
        let mut groups = HashMap::new();
        for (k, _) in top {
            let (_, node, args) = &members[&k];
            // All four Import fields are required by the worker's boot `FromJson` deriving.
            let imports: Vec<Value> = node.import_specs.iter().map(|i| json!({"module": i.module, "importAll": i.import_all, "isExported": i.is_exported, "isMeta": i.is_meta})).collect();
            // PID-free template used to compute the persistent broker's `parent_key` so separate
            // invocations hit the warm parent instead of hashing `.turbo_build_zygote_<pid>_<k>`.
            let boot_tpl = json!({"imports": imports, "isModule": node.is_module, "setupPath": "", "encodedArgs": args.join("\n")});
            let Ok(bt_str) = serde_json::to_string(&boot_tpl) else { continue };
            let (boot_dir, setup_json) = if persist {
                // Broker path builds `setup.json` lazily on dispatch and writes under its own dir.
                (None, None)
            } else {
                let Ok(setup) = super::publish::build_setup_json(cfg, dag, node, None, None) else { continue };
                // Groups with dynlib/plugin loads are refused (the parent cone must stay quiesced).
                if setup["dynlibs"].as_array().is_some_and(|a| !a.is_empty()) || setup["plugins"].as_array().is_some_and(|a| !a.is_empty()) { continue; }
                let bdir = node.pkg_root.join(".lake/build").join(format!(".turbo_build_zygote_{pid}_{k}"));
                if fs::create_dir_all(&bdir).is_err() { continue; }
                let setup_path = bdir.join("setup.json");
                let mut boot_on_disk = boot_tpl;
                boot_on_disk["setupPath"] = Value::String(setup_path.display().to_string());
                let (Ok(sb), Ok(bb)) = (serde_json::to_string(&setup), serde_json::to_string(&boot_on_disk)) else { continue };
                if fs::write(&setup_path, sb.as_bytes()).is_err() || fs::write(bdir.join("boot.json"), bb.as_bytes()).is_err() { continue; }
                (Some(bdir), Some(sb))
            };
            groups.insert(
                k.clone(),
                Arc::new(GroupState {
                    key: k,
                    boot_dir,
                    pkg_root: node.pkg_root.clone(),
                    boot_json_template: bt_str,
                    setup_json,
                    parent: Mutex::new(None),
                    dead: AtomicBool::new(false),
                }),
            );
        }
        let persist_socket = persist.then(|| {
            let mut h = blake3::Hasher::new();
            h.update(b"build-zygote-broker-v1:");
            h.update(crate::TURBO_LEAN_BUILD_EPOCH.as_bytes());
            h.update(store_root.as_os_str().as_encoded_bytes());
            h.update(cfg.root_pkg.pkg_root.as_os_str().as_encoded_bytes());
            #[cfg(unix)]
            let uid = unsafe { libc::geteuid() };
            #[cfg(not(unix))]
            let uid = 0u32;
            let fname = format!("{}.sock", &h.finalize().to_hex()[..16]);
            let cand = std::env::temp_dir().join(format!("tl-bz-{uid}")).join(&fname);
            if cand.as_os_str().len() < 100 {
                cand
            } else {
                PathBuf::from("/tmp").join(format!("tl-bz-{uid}")).join(fname)
            }
        });
        (!groups.is_empty()).then(|| BuildZygotePool {
            groups: Mutex::new(groups),
            excluded_mods,
            store_root: store_root.to_path_buf(),
            persist_socket,
        })
    }

    fn fb(node: &ModuleNode) -> Option<String> {
        BUILD_ZYGOTE_FALLBACKS.fetch_add(1, Ordering::Relaxed);
        super::publish::record_scheduler_test_event("build_zygote_fallback", std::slice::from_ref(&node.module_name));
        None
    }

    /// Attempt one CoW request for `node`; `Some(stdout_json)` = CoW hit — the caller skips the
    /// stock `lean` subprocess and runs its unchanged verification tail on the reply text.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn try_dispatch(&self, cfg: &ProjectConfig, dag: &ModuleDag, node: &ModuleNode, tmp_olean: &Path, tmp_ilean: &Path, lp: &str, ld: &str, timeout: Duration, lean_threads: usize) -> Option<String> {
        if self.excluded_mods.contains(&node.module_name) { return None; }
        let (key, _) = group_key_and_args(node)?; let gs = { self.groups.lock().unwrap().get(&key).cloned()? };
        if gs.dead.load(Ordering::Relaxed) { return Self::fb(node); }
        // Direct imports must already be published (the parent cone-loads them via importArts).
        if !(node.external_olean_deps.iter().all(|(_, p)| p.exists()) && node.direct_dag_deps.iter().all(|m| dag.nodes.get(m).is_some_and(|n| n.olean_path.exists()))) { return Self::fb(node); }
        // F1: the child's reply travels via an atomic tmp+rename file in this module's private tmp
        // dir, so the parent mutex is held ONLY for the sub-millisecond send + `{"spawned":true}`
        // handshake — every worker thread of the group forks and elaborates in parallel. Booting
        // the parent (~1s cone import) happens under the same mutex once, and its wait is covered
        // by the handshake timeout below.
        let reply_path = tmp_olean.with_file_name("zygote_reply.json");
        let req_val = json!({"modName": node.module_name, "srcPath": node.src_path.display().to_string(), "oleanPath": tmp_olean.display().to_string(), "ileanPath": tmp_ilean.display().to_string(), "replyPath": reply_path.display().to_string(), "threads": lean_threads});
        let child_pid = if let Some(ref sock_path) = self.persist_socket {
            // Serialize per-group broker handshake under `gs.parent` and re-check `gs.dead` so
            // concurrent workers in the same group never pile up behind a hung parent (Astra B1).
            let _pg = gs.parent.lock().unwrap_or_else(|e| e.into_inner());
            if gs.dead.load(Ordering::Relaxed) {
                return Self::fb(node);
            }
            let pid = self.dispatch_via_broker(sock_path, cfg, dag, node, &gs, &req_val, lp, ld, timeout);
            if pid.is_none() {
                gs.dead.store(true, Ordering::Relaxed);
            }
            pid
        } else {
            let mut pg = gs.parent.lock().unwrap_or_else(|e| e.into_inner());
            if gs.dead.load(Ordering::Relaxed) { return Self::fb(node); }
            if pg.is_none() { match self.spawn_parent(cfg, &gs, lp, ld) {
                Some(p) => *pg = Some(p),
                None => { gs.dead.store(true, Ordering::Relaxed); return Self::fb(node); }
            } }
            let p = pg.as_mut().unwrap(); let ppid = p.child.id();
            // Trailing `\n`: the parent reads requests with `IO.getLine`, which blocks until a newline.
            let req = req_val.to_string() + "\n";
            // A slow/hung parent is killed via its process group (which also kills any forked
            // elaboration child) and fails the whole group closed.
            let res = std::thread::scope(|s| {
                let (tx, rx) = std::sync::mpsc::channel::<(usize, String)>();
                let Parent { stdin, stdout, .. } = &mut *p;
                s.spawn(move || { let mut line = String::new(); let n = stdout.read_line(&mut line).unwrap_or(0); let _ = tx.send((n, line)); });
                let wrote = stdin.write_all(req.as_bytes()).and_then(|_| stdin.flush()).is_ok();
                match rx.recv_timeout(timeout) {
                    Ok((n, line)) if n > 0 && wrote => Some(line),
                    _ => { gs.dead.store(true, Ordering::Relaxed); unsafe { libc::killpg(ppid as i32, libc::SIGKILL) }; None }
                }
            });
            let pid = res.and_then(|line| serde_json::from_str::<Value>(&line).ok())
                .filter(|r| r["spawned"].as_bool() == Some(true))
                .and_then(|r| r["pid"].as_u64().filter(|&v| v > 0 && v <= i32::MAX as u64).map(|v| v as u32));
            // Any failed/malformed/invalid-PID handshake latches `dead` before killing the parent
            // group once, reaps it, and fails every later dispatch of the group closed to stock.
            if pid.is_none() { if !gs.dead.swap(true, Ordering::Relaxed) { unsafe { libc::killpg(ppid as i32, libc::SIGKILL) }; } if let Some(mut dead) = pg.take() { let _ = dead.child.wait(); } }
            pid
        };
        let Some(pid) = child_pid else { return Self::fb(node) };
        // F1: block on the child's atomic reply. 2 ms polling adds <1 ms average latency on a
        // 50-500 ms compile with ~0% CPU; `kill(pid, 0)` (ESRCH the instant the SIGCHLD-ignored
        // parent's kernel auto-reaps) detects a crashed child immediately, and a hung child is
        // SIGKILLed alone — the parent stays healthy for every other worker. An `ok:false` or
        // unreadable reply fails closed only this module (the stock rerun shows the diagnostics).
        let deadline = std::time::Instant::now() + timeout;
        loop {
            if reply_path.exists() {
                // Strict structured response validation (V3-ZYGOTE-GRAMMAR): require `ok == true`,
                // an explicit string `stdout_json`, and every non-empty diagnostic line to be a
                // valid JSON object without `severity`/`level == "error"`. Any violation fails
                // closed to stock `lean` BEFORE recording a CoW hit or dispatch event.
                let validated = fs::read_to_string(&reply_path).ok()
                    .and_then(|l| serde_json::from_str::<Value>(&l).ok())
                    .filter(|r| r["ok"].as_bool() == Some(true))
                    .and_then(|r| r["stdout_json"].as_str().map(str::to_string))
                    .filter(|s| s.lines().filter(|l| !l.trim().is_empty()).all(|l| {
                        serde_json::from_str::<Value>(l).ok().and_then(|v| v.as_object().cloned()).is_some_and(|obj| {
                            !matches!(obj.get("severity").and_then(|v| v.as_str()), Some(sev) if sev.eq_ignore_ascii_case("error"))
                                && !matches!(obj.get("level").and_then(|v| v.as_str()), Some(lvl) if lvl.eq_ignore_ascii_case("error"))
                        })
                    }));
                return match validated {
                    Some(stdout_json) => {
                        BUILD_ZYGOTE_HITS.fetch_add(1, Ordering::Relaxed);
                        super::publish::record_scheduler_test_event("build_zygote_dispatch", std::slice::from_ref(&node.module_name));
                        Some(stdout_json)
                    }
                    None => Self::fb(node),
                };
            }
            if unsafe { libc::kill(pid as i32, 0) } != 0 { return Self::fb(node); }
            if std::time::Instant::now() >= deadline {
                // Fail the whole group closed on a timed-out child so a systematic post-fork hang
                // (e.g. an allowlisted dependency elaborator touching `lean::global_ev`) never
                // stalls every remaining sibling in the group for `N * timeout`.
                gs.dead.store(true, Ordering::Relaxed);
                unsafe { libc::kill(pid as i32, libc::SIGKILL) };
                if let Some(ref sock_path) = self.persist_socket {
                    self.evict_broker_group(sock_path, &gs.key);
                }
                if let Ok(mut pg) = gs.parent.lock() {
                    if let Some(mut dead) = pg.take() {
                        unsafe { libc::killpg(dead.child.id() as i32, libc::SIGKILL) };
                        let _ = dead.child.wait();
                    }
                }
                return Self::fb(node);
            }
            std::thread::sleep(Duration::from_millis(2));
        }
    }

    fn spawn_parent(&self, cfg: &ProjectConfig, gs: &GroupState, lp: &str, ld: &str) -> Option<Parent> {
        let boot_dir = gs.boot_dir.as_ref()?;
        let zygote = crate::zygote::ensure_zygote_binary_at(&self.store_root, &cfg.lean_bin, &crate::zygote::build_auditor_bootstrap_env(cfg)).ok()?;
        let mut cmd = Command::new(&zygote);
        cmd.arg("--build-module").arg(boot_dir.join("boot.json")).current_dir(&gs.pkg_root)
            .env("PATH", super::dag::verifier_path(&cfg.lean_bin)).env("LEAN", &cfg.lean_bin)
            .env("LEAN_PATH", lp).env("LD_LIBRARY_PATH", ld)
            .env("LEAN_STACK_SIZE_KB", std::env::var("LEAN_STACK_SIZE_KB").unwrap_or_else(|_| "262144".into()))
            .process_group(0).stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::null());
        match crate::zygote::derive_lean_sysroot_from_bin(&cfg.lean_bin) {
            Some(s) => { cmd.env("LEAN_SYSROOT", s); } None => { cmd.env_remove("LEAN_SYSROOT"); }
        }
        let mut child = cmd.spawn().ok()?;
        let stdin = child.stdin.take()?; let stdout = std::io::BufReader::new(child.stdout.take()?);
        Some(Parent { child, stdin, stdout })
    }

    #[cfg(unix)]
    fn evict_broker_group(&self, sock_path: &Path, group_key: &str) {
        use std::os::unix::net::UnixStream;
        if let Ok(mut stream) = UnixStream::connect(sock_path) {
            let _ = stream.set_write_timeout(Some(Duration::from_secs(2)));
            let msg = json!({"action": "evict_group", "group_key": group_key}).to_string() + "\n";
            let _ = stream.write_all(msg.as_bytes());
            let _ = stream.flush();
        }
    }

    #[cfg(not(unix))]
    fn evict_broker_group(&self, _sock_path: &Path, _group_key: &str) {}

    #[cfg(unix)]
    #[allow(clippy::too_many_arguments)]
    fn dispatch_via_broker(&self, sock_path: &Path, cfg: &ProjectConfig, dag: &ModuleDag, node: &ModuleNode, gs: &GroupState, req_val: &Value, lp: &str, ld: &str, timeout: Duration) -> Option<u32> {
        use std::os::unix::net::UnixStream;
        let setup_json = match gs.setup_json.as_deref() {
            Some(s) => s.to_string(),
            None => {
                let setup = super::publish::build_setup_json(cfg, dag, node, None, None).ok()?;
                if setup["dynlibs"].as_array().is_some_and(|a| !a.is_empty()) || setup["plugins"].as_array().is_some_and(|a| !a.is_empty()) { return None; }
                serde_json::to_string(&setup).ok()?
            }
        };
        let zygote = crate::zygote::ensure_zygote_binary_at(&self.store_root, &cfg.lean_bin, &crate::zygote::build_auditor_bootstrap_env(cfg)).ok()?;
        let stack_kb = std::env::var("LEAN_STACK_SIZE_KB").unwrap_or_else(|_| "262144".into());
        let sysroot = crate::zygote::derive_lean_sysroot_from_bin(&cfg.lean_bin).map(|p| p.display().to_string());
        let vpath = super::dag::verifier_path(&cfg.lean_bin);
        // Bind parent key to all spawn inputs AND live stat signatures of every transitive
        // imported `.olean` + companion artifacts (`.olean.server`, `.olean.private`, `.ir`,
        // `.ir.sig`) so any upstream edit immediately rotates the persistent parent.
        let mut pk_h = blake3::Hasher::new();
        pk_h.update(b"persist-zygote-parent-v3:");
        for b in [crate::TURBO_LEAN_BUILD_EPOCH.as_bytes(), gs.key.as_bytes(), zygote.as_os_str().as_encoded_bytes(), cfg.lean_bin.as_os_str().as_encoded_bytes(), gs.pkg_root.as_os_str().as_encoded_bytes(), gs.boot_json_template.as_bytes(), setup_json.as_bytes(), vpath.as_bytes(), lp.as_bytes(), ld.as_bytes(), stack_kb.as_bytes(), sysroot.as_deref().unwrap_or("").as_bytes()] {
            pk_h.update(&(b.len() as u64).to_le_bytes()); pk_h.update(b);
        }
        let mut dep_oleans: Vec<PathBuf> = node.external_olean_deps.iter().map(|(_, p)| p.clone()).collect();
        for m in &node.expected_all_deps {
            if let Some(dn) = dag.nodes.get(m) { dep_oleans.push(dn.olean_path.clone()); }
        }
        dep_oleans.sort(); dep_oleans.dedup();
        for op in &dep_oleans {
            for (_, art_p) in super::freshness::olean_artifact_paths(op) {
                if let Some(sig) = super::freshness::path_regular_stat_sig_nofollow(&art_p) {
                    pk_h.update(art_p.as_os_str().as_encoded_bytes());
                    for n in [sig.dev, sig.ino, sig.size] { pk_h.update(&n.to_le_bytes()); }
                    for n in [sig.mtime_sec, sig.mtime_nsec, sig.ctime_sec, sig.ctime_nsec] { pk_h.update(&n.to_le_bytes()); }
                } else if art_p == *op { return None; }
            }
        }
        let parent_key = pk_h.finalize().to_hex()[..32].to_string();
        if let Some(dir) = sock_path.parent() { crate::shm_cache::ensure_private_dir_all(dir).ok()?; }
        let mut stream = match UnixStream::connect(sock_path) {
            Ok(s) => s,
            Err(_) => {
                let exe = std::env::current_exe().ok()?;
                if let Ok(mut child) = Command::new(exe).arg("build-zygote-broker").arg("--socket").arg(sock_path)
                    .stdin(Stdio::null()).stdout(Stdio::null()).stderr(Stdio::null()).process_group(0).spawn()
                {
                    let _ = std::thread::Builder::new().name("zygote-broker-reap".into()).spawn(move || { let _ = child.wait(); });
                }
                let mut conn = None;
                for _ in 0..40 {
                    std::thread::sleep(Duration::from_millis(15));
                    if let Ok(s) = UnixStream::connect(sock_path) { conn = Some(s); break; }
                }
                conn?
            }
        };
        let _ = stream.set_read_timeout(Some(timeout));
        let _ = stream.set_write_timeout(Some(Duration::from_secs(5)));
        let env_obj = json!({
            "PATH": vpath, "LEAN": cfg.lean_bin.display().to_string(), "LEAN_PATH": lp,
            "LD_LIBRARY_PATH": ld, "LEAN_STACK_SIZE_KB": stack_kb, "LEAN_SYSROOT": sysroot,
        });
        let msg = json!({
            "action": "dispatch", "group_key": gs.key, "parent_key": parent_key,
            "zygote_bin": zygote.display().to_string(), "boot_json": gs.boot_json_template, "setup_json": setup_json,
            "pkg_root": gs.pkg_root.display().to_string(), "env": env_obj, "req": req_val,
            "timeout_ms": timeout.as_millis().clamp(1000, 60_000) as u64,
        }).to_string() + "\n";
        stream.write_all(msg.as_bytes()).ok()?; stream.flush().ok()?;
        let mut line = String::new();
        std::io::BufReader::new(stream).read_line(&mut line).ok()?;
        let parsed = serde_json::from_str::<Value>(&line).ok()?;
        if parsed["spawned"].as_bool() != Some(true) { return None; }
        if parsed["broker_reused"].as_bool() == Some(true) { BUILD_ZYGOTE_BROKER_REUSED.fetch_add(1, Ordering::Relaxed); }
        parsed["pid"].as_u64().filter(|&v| v > 0 && v <= i32::MAX as u64).map(|v| v as u32)
    }

    #[cfg(not(unix))]
    #[allow(clippy::too_many_arguments)]
    fn dispatch_via_broker(&self, _: &Path, _: &ProjectConfig, _: &ModuleDag, _: &ModuleNode, _: &GroupState, _: &Value, _: &str, _: &str, _: Duration) -> Option<u32> {
        None
    }
}

#[cfg(unix)]
fn proc_rss_anon_kib(pid: u32) -> u64 {
    fs::read_to_string(format!("/proc/{pid}/status")).ok().and_then(|txt| {
        txt.lines().find_map(|l| l.strip_prefix("RssAnon:")?.split_whitespace().next()?.parse().ok())
    }).unwrap_or(0)
}

#[cfg(unix)]
fn kill_and_clean_parent(mut p: Parent, boot_dir: &Path) {
    unsafe { libc::killpg(p.child.id() as i32, libc::SIGKILL) };
    let _ = p.child.wait();
    let _ = fs::remove_dir_all(boot_dir);
}

#[cfg(unix)]
pub fn run_persistent_broker(socket: &Path, idle_secs: u64) -> anyhow::Result<()> {
    use std::os::unix::fs::PermissionsExt;
    use std::os::unix::net::UnixListener;
    anyhow::ensure!(socket.as_os_str().len() < 104, "build-zygote broker socket path exceeds Unix SUN_LEN: {}", socket.display());
    if let Some(dir) = socket.parent() { crate::shm_cache::ensure_private_dir_all(dir)?; }
    let lock_p = socket.with_extension("lock");
    let Ok(Some(_lock)) = crate::shm_cache::acquire_flock(&lock_p, true, true) else { return Ok(()); };
    let _ = fs::remove_file(socket);
    let listener = UnixListener::bind(socket)?;
    let _ = fs::set_permissions(socket, fs::Permissions::from_mode(0o600));
    listener.set_nonblocking(true)?;
    let boot_base = socket.with_extension("boots");
    let _ = fs::create_dir_all(&boot_base);
    struct Entry { group_key: String, parent: Parent, boot_dir: PathBuf, last_used: std::time::Instant }
    let mut pool: HashMap<String, Entry> = HashMap::new();
    let mut failed_keys: HashMap<String, std::time::Instant> = HashMap::new();
    let max_parents: usize = 4;
    let max_rss_kib: u64 = 4 * 1024 * 1024;
    let mut last_activity = std::time::Instant::now();
    loop {
        match listener.accept() {
            Ok((mut stream, _)) => {
                last_activity = std::time::Instant::now();
                let _ = stream.set_read_timeout(Some(Duration::from_secs(10)));
                let mut line = String::new();
                if std::io::BufReader::new(&stream).read_line(&mut line).unwrap_or(0) == 0 { continue; }
                let Ok(v) = serde_json::from_str::<Value>(&line) else {
                    let _ = stream.write_all(b"{\"spawned\":false}\n");
                    continue;
                };
                if v["action"].as_str() == Some("evict_group") {
                    if let Some(gk) = v["group_key"].as_str() {
                        let doomed: Vec<String> = pool.iter().filter(|(_, e)| e.group_key == gk).map(|(k, _)| k.clone()).collect();
                        for k in doomed {
                            if let Some(old) = pool.remove(&k) { kill_and_clean_parent(old.parent, &old.boot_dir); }
                        }
                    }
                    continue;
                }
                let Some(pk) = v["parent_key"].as_str().map(str::to_string) else {
                    let _ = stream.write_all(b"{\"spawned\":false}\n");
                    continue;
                };
                failed_keys.retain(|_, t| t.elapsed() < Duration::from_secs(60));
                if failed_keys.contains_key(&pk) {
                    let _ = stream.write_all(b"{\"spawned\":false}\n");
                    let _ = stream.flush();
                    continue;
                }
                let gk = v["group_key"].as_str().unwrap_or("").to_string();
                let handshake_timeout = Duration::from_millis(v["timeout_ms"].as_u64().unwrap_or(30_000).clamp(1000, 60_000));
                let broker_reused = pool.contains_key(&pk);
                if !broker_reused {
                    while pool.len() >= max_parents
                        || pool.values().map(|e| proc_rss_anon_kib(e.parent.child.id())).sum::<u64>() > max_rss_kib
                    {
                        let Some(oldest) = pool.iter().min_by_key(|(_, e)| e.last_used).map(|(k, _)| k.clone()) else { break };
                        if let Some(old) = pool.remove(&oldest) { kill_and_clean_parent(old.parent, &old.boot_dir); }
                    }
                    let bdir = boot_base.join(&pk);
                    let _ = fs::create_dir_all(&bdir);
                    let (setup_p, boot_p) = (bdir.join("setup.json"), bdir.join("boot.json"));
                    let spawned = (|| -> Option<Parent> {
                        let mut boot_v: Value = serde_json::from_str(v["boot_json"].as_str()?).ok()?;
                        boot_v["setupPath"] = Value::String(setup_p.display().to_string());
                        fs::write(&setup_p, v["setup_json"].as_str()?.as_bytes()).ok()?;
                        fs::write(&boot_p, serde_json::to_vec(&boot_v).ok()?).ok()?;
                        let mut cmd = Command::new(v["zygote_bin"].as_str()?);
                        cmd.env_clear().arg("--build-module").arg(&boot_p).current_dir(v["pkg_root"].as_str()?)
                            .process_group(0).stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::null());
                        if let Some(env_map) = v["env"].as_object() {
                            for (ek, ev) in env_map { if let Some(s) = ev.as_str() { cmd.env(ek, s); } }
                        }
                        let mut child = cmd.spawn().ok()?;
                        let (stdin, stdout) = (child.stdin.take()?, std::io::BufReader::new(child.stdout.take()?));
                        Some(Parent { child, stdin, stdout })
                    })();
                    if let Some(parent) = spawned {
                        pool.insert(pk.clone(), Entry { group_key: gk, parent, boot_dir: bdir, last_used: std::time::Instant::now() });
                    } else {
                        let _ = fs::remove_dir_all(&bdir);
                        let _ = stream.write_all(b"{\"spawned\":false}\n");
                        continue;
                    }
                }
                let req_line = v["req"].to_string() + "\n";
                let mut reply_out = "{\"spawned\":false}\n".to_string();
                let mut remove_pk = false;
                if let Some(ent) = pool.get_mut(&pk) {
                    ent.last_used = std::time::Instant::now();
                    let ppid = ent.parent.child.id();
                    let Parent { stdin, stdout, .. } = &mut ent.parent;
                    let res = std::thread::scope(|s| {
                        let (tx, rx) = std::sync::mpsc::channel::<(usize, String)>();
                        s.spawn(move || { let mut resp = String::new(); let n = stdout.read_line(&mut resp).unwrap_or(0); let _ = tx.send((n, resp)); });
                        let ok_w = stdin.write_all(req_line.as_bytes()).and_then(|_| stdin.flush()).is_ok();
                        match rx.recv_timeout(handshake_timeout) {
                            Ok((n, resp)) if ok_w && n > 0 && resp.contains("\"spawned\":true") => Some(resp),
                            _ => { unsafe { libc::killpg(ppid as i32, libc::SIGKILL) }; None }
                        }
                    });
                    match res {
                        Some(resp) => {
                            if let Ok(mut rv) = serde_json::from_str::<Value>(&resp) {
                                rv["broker_reused"] = Value::Bool(broker_reused);
                                reply_out = rv.to_string() + "\n";
                            } else {
                                reply_out = resp;
                            }
                        }
                        None => remove_pk = true,
                    }
                }
                if remove_pk {
                    failed_keys.insert(pk.clone(), std::time::Instant::now());
                    if let Some(dead) = pool.remove(&pk) { kill_and_clean_parent(dead.parent, &dead.boot_dir); }
                }
                let _ = stream.write_all(reply_out.as_bytes());
                let _ = stream.flush();
            }
            Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                if last_activity.elapsed() >= Duration::from_secs(idle_secs) { break; }
                std::thread::sleep(Duration::from_millis(25));
            }
            Err(_) => break,
        }
    }
    for (_, ent) in pool.drain() { kill_and_clean_parent(ent.parent, &ent.boot_dir); }
    let _ = fs::remove_dir_all(&boot_base);
    let _ = fs::remove_file(socket);
    Ok(())
}

#[cfg(not(unix))]
pub fn run_persistent_broker(_socket: &Path, _idle_secs: u64) -> anyhow::Result<()> {
    Ok(())
}

impl Drop for BuildZygotePool {
    fn drop(&mut self) {
        let groups: Vec<Arc<GroupState>> = { self.groups.lock().unwrap().drain().map(|(_, v)| v).collect() }; let mut killed = 0usize;
        for gs in groups {
            // RAII: kill + reap every parent (process-group kill also reaps forked children) and
            // remove the boot dir; nothing may outlive the build.
            if let Ok(mut pg) = gs.parent.lock() {
                if let Some(mut p) = pg.take() { unsafe { libc::killpg(p.child.id() as i32, libc::SIGKILL) }; let _ = p.child.wait(); killed += 1; }
            }
            if let Some(ref bdir) = gs.boot_dir {
                let _ = fs::remove_dir_all(bdir);
            }
        }
        if std::env::var(STATS_ENV).is_ok_and(|v| v != "0") || std::env::var("TURBO_LEAN_PROFILE_PHASES").is_ok_and(|v| matches!(v.trim(), "1" | "true" | "yes")) {
            eprintln!("turbo-lean: build-zygote hits={} broker_reused={} fallbacks={} parents_killed={} persist={}", BUILD_ZYGOTE_HITS.load(Ordering::Relaxed), BUILD_ZYGOTE_BROKER_REUSED.load(Ordering::Relaxed), BUILD_ZYGOTE_FALLBACKS.load(Ordering::Relaxed), killed, self.persist_socket.is_some());
        }
    }
}
