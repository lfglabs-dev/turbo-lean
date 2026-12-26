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
const STATS_ENV: &str = "TURBO_LEAN_BUILD_ZYGOTE_STATS";
pub(crate) static BUILD_ZYGOTE_HITS: AtomicU64 = AtomicU64::new(0);
pub(crate) static BUILD_ZYGOTE_FALLBACKS: AtomicU64 = AtomicU64::new(0);

struct Parent { child: Child, stdin: ChildStdin, stdout: std::io::BufReader<ChildStdout> }
struct GroupState { boot_dir: PathBuf, pkg_root: PathBuf, parent: Mutex<Option<Parent>>, dead: AtomicBool }
pub(crate) struct BuildZygotePool { groups: Mutex<HashMap<String, Arc<GroupState>>>, excluded_mods: HashSet<String>, store_root: PathBuf }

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
        let mut members: HashMap<String, (usize, &ModuleNode, Vec<String>)> = HashMap::new();
        for node in dag.nodes.values() {
            if excluded_mods.contains(&node.module_name) { continue; }
            if let Some((k, args)) = group_key_and_args(node) { members.entry(k).or_insert((0, node, args)).0 += 1; }
        }
        let mut top: Vec<(String, usize)> = members.iter().filter(|(_, (c, _, _))| *c >= 2).map(|(k, (c, _, _))| (k.clone(), *c)).collect();
        top.sort_by(|a, b| b.1.cmp(&a.1)); top.truncate(4); let pid = std::process::id(); let mut groups = HashMap::new();
        for (k, _) in top {
            let (_, node, args) = &members[&k];
            let Ok(setup) = super::publish::build_setup_json(cfg, dag, node, None, None) else { continue };
            // Groups with dynlib/plugin loads are refused (the parent cone must stay quiesced).
            if setup["dynlibs"].as_array().is_some_and(|a| !a.is_empty()) || setup["plugins"].as_array().is_some_and(|a| !a.is_empty()) { continue; }
            let boot_dir = node.pkg_root.join(".lake/build").join(format!(".turbo_build_zygote_{pid}_{k}"));
            if fs::create_dir_all(&boot_dir).is_err() { continue; }
            let setup_path = boot_dir.join("setup.json");
            // All four Import fields are required by the worker's boot `FromJson` deriving.
            let imports: Vec<Value> = node.import_specs.iter().map(|i| json!({"module": i.module, "importAll": i.import_all, "isExported": i.is_exported, "isMeta": i.is_meta})).collect();
            let boot = json!({"imports": imports, "isModule": node.is_module, "setupPath": setup_path.display().to_string(), "encodedArgs": args.join("\n")});
            let (Ok(sb), Ok(bb)) = (serde_json::to_vec(&setup), serde_json::to_vec(&boot)) else { continue };
            if fs::write(&setup_path, &sb).is_err() || fs::write(boot_dir.join("boot.json"), &bb).is_err() { continue; }
            groups.insert(k, Arc::new(GroupState { boot_dir, pkg_root: node.pkg_root.clone(), parent: Mutex::new(None), dead: AtomicBool::new(false) }));
        }
        (!groups.is_empty()).then(|| BuildZygotePool { groups: Mutex::new(groups), excluded_mods, store_root: store_root.to_path_buf() })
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
        let child_pid = {
            let mut pg = gs.parent.lock().unwrap_or_else(|e| e.into_inner());
            if gs.dead.load(Ordering::Relaxed) { return Self::fb(node); }
            if pg.is_none() { match self.spawn_parent(cfg, &gs, lp, ld) {
                Some(p) => *pg = Some(p),
                None => { gs.dead.store(true, Ordering::Relaxed); return Self::fb(node); }
            } }
            let p = pg.as_mut().unwrap(); let ppid = p.child.id();
            // Trailing `\n`: the parent reads requests with `IO.getLine`, which blocks until a newline.
            let req = json!({"modName": node.module_name, "srcPath": node.src_path.display().to_string(), "oleanPath": tmp_olean.display().to_string(), "ileanPath": tmp_ilean.display().to_string(), "replyPath": reply_path.display().to_string(), "threads": lean_threads}).to_string() + "\n";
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
        let zygote = crate::zygote::ensure_zygote_binary_at(&self.store_root, &cfg.lean_bin, &crate::zygote::build_auditor_bootstrap_env(cfg)).ok()?;
        let mut cmd = Command::new(&zygote);
        cmd.arg("--build-module").arg(gs.boot_dir.join("boot.json")).current_dir(&gs.pkg_root)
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
            let _ = fs::remove_dir_all(&gs.boot_dir);
        }
        if std::env::var(STATS_ENV).is_ok_and(|v| v != "0") {
            eprintln!("turbo-lean: build-zygote hits={} fallbacks={} parents_killed={}", BUILD_ZYGOTE_HITS.load(Ordering::Relaxed), BUILD_ZYGOTE_FALLBACKS.load(Ordering::Relaxed), killed);
        }
    }
}
