//! Native zero-`lake` linking of `lean_exe` targets (`TURBO_LEAN_NATIVE_LINK=1` / `--native-link`,
//! with the optional `lean-native` lowering hook `TURBO_LEAN_NATIVE_BIN` / `--lean-native`).
//!
//! Lake normally links executables through `lake build @pkg/exe:exe`, which re-runs its own
//! dependency resolution and compiles the whole transitive module closure. Native linking instead:
//!
//! 1. walks the transitive `.olean` import closure of the exe root (zero re-elaboration),
//! 2. packs every dependency package's modules into a deterministic, content-addressed
//!    `libdepcone_<pkg>_<key16>.a` archive cached under `${TURBO_LEAN_HOME}/cone-native/`
//!    (optionally mirrored through the `cache artifact-push`/`artifact-pull` CAS protocol with
//!    `TURBO_LEAN_CAS_CONE_NATIVE=1`),
//! 3. compiles the root package's objects, and
//! 4. links everything with the toolchain's `leanc` through a `@link.rsp` response file, so
//!    `ARG_MAX` is never exceeded even for thousands of objects — without spawning `lake` once.

use anyhow::{Context, Result};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::module_builder::{
    build_lean_search_path, module_name_to_rel_slash, olean_search_dirs,
    read_olean_binary_imports_cached, resolve_olean_along_search_dirs, PackageConfig,
    ProjectConfig, ResolvedExeLinkTarget, ToolchainExecutables,
};
use super::find_resolved_exe_cfg;

/// Enables native executable linking (also `--native-link`).
pub const NATIVE_LINK_ENV: &str = "TURBO_LEAN_NATIVE_LINK";
/// Optional path to the external `lean-native` binary for hybrid native lowering.
pub const LEAN_NATIVE_BIN_ENV: &str = "TURBO_LEAN_NATIVE_BIN";
/// Mirrors built dependency-cone archives through the CAS artifact protocol.
pub const CAS_CONE_NATIVE_ENV: &str = "TURBO_LEAN_CAS_CONE_NATIVE";
/// Where dependency-cone object archives are cached.
pub const CONE_NATIVE_DIR: &str = "cone-native";
/// Flags `leanc` uses for every native-link object; part of the archive cache key.
pub const LEANC_COMPILE_FLAGS: &str = "-c -O3 -DNDEBUG -fPIC -DLEAN_EXPORTING";

pub fn native_link_enabled() -> bool {
    std::env::var(NATIVE_LINK_ENV)
        .ok()
        .is_some_and(|v| crate::shm_cache::parse_relaxed_bool(v.trim()) == Some(true))
}

pub fn lean_native_bin() -> Option<PathBuf> {
    std::env::var_os(LEAN_NATIVE_BIN_ENV)
        .map(PathBuf::from)
        .filter(|p| !p.as_os_str().is_empty())
}

fn cas_cone_native_enabled() -> bool {
    std::env::var(CAS_CONE_NATIVE_ENV)
        .ok()
        .is_some_and(|v| crate::shm_cache::parse_relaxed_bool(v.trim()) == Some(true))
}

fn turbo_home() -> PathBuf {
    crate::shm_cache::cache_root()
}

fn sanitize_archive_pkg_name(name: &str) -> String {
    let s: String = name
        .bytes()
        .map(|b| {
            if b.is_ascii_alphanumeric() || b == b'_' {
                b as char
            } else {
                '_'
            }
        })
        .collect();
    if s.is_empty() { "_".to_string() } else { s }
}

/// One workspace module of a native link closure.
struct NativeModule<'a> {
    module_name: String,
    pkg: &'a PackageConfig,
    is_root_pkg: bool,
}

/// The transitive `.olean` import closure of `root_module_olean` along the workspace search path,
/// skipping toolchain stdlib modules (their `.olean`s live under `toolchain_lib_lean`). Never
/// re-elaborates: every import must resolve to an existing `.olean` or the link fails closed.
fn olean_import_closure<'a>(
    cfg: &'a ProjectConfig,
    root_module_olean: &Path,
) -> Result<Vec<NativeModule<'a>>> {
    let (lean_path, _) = build_lean_search_path(cfg, false);
    let dirs = olean_search_dirs(&lean_path, &cfg.toolchain_lib_lean);
    let toolchain_lib = &cfg.toolchain_lib_lean;
    let mut modules: BTreeMap<String, NativeModule<'a>> = BTreeMap::new();
    let mut pending: Vec<PathBuf> = vec![root_module_olean.to_path_buf()];
    while let Some(olean) = pending.pop() {
        let rel = olean
            .with_extension("")
            .file_name()
            .map(|n| n.to_string_lossy().into_owned())
            .unwrap_or_default();
        // The module this `.olean` belongs to (the exe root is the seed; every other entry is
        // an import resolved below). Reconstruct the dotted name from the owning package.
        if let Some(owner) = std::iter::once(&cfg.root_pkg)
            .chain(cfg.dep_pkgs.iter())
            .find(|p| olean.starts_with(p.build_root().join(&p.lean_lib_dir)))
        {
            let name = {
                let abs = olean
                    .with_extension("")
                    .strip_prefix(owner.build_root().join(&owner.lean_lib_dir))
                    .map(|p| p.to_string_lossy().replace('/', "."))
                    .unwrap_or_else(|_| rel);
                abs
            };
            if !name.is_empty() && !modules.contains_key(&name) {
                modules.insert(
                    name.clone(),
                    NativeModule {
                        module_name: name.clone(),
                        pkg: owner,
                        is_root_pkg: owner.pkg_root == cfg.root_pkg.pkg_root,
                    },
                );
            }
        }
        let (imports, _is_module) = read_olean_binary_imports_cached(&olean)
            .with_context(|| format!("Failed to parse imports of `{}`", olean.display()))?;
        for imp in imports {
            let name = imp.module;
            if name.is_empty() || modules.contains_key(&name) {
                continue;
            }
            let Some(resolved) = resolve_olean_along_search_dirs(&dirs, &name) else {
                anyhow::bail!(
                    "native link: import `{name}` of `{}` does not resolve along the workspace search path",
                    olean.display()
                );
            };
            if !toolchain_lib.as_os_str().is_empty() && resolved.starts_with(toolchain_lib) {
                continue;
            }
            let Some(pkg) = std::iter::once(&cfg.root_pkg)
                .chain(cfg.dep_pkgs.iter())
                .find(|p| resolved.starts_with(p.build_root().join(&p.lean_lib_dir)))
            else {
                anyhow::bail!(
                    "native link: module `{name}` resolves to `{}` outside every workspace package",
                    resolved.display()
                );
            };
            pending.push(resolved);
            modules.insert(
                name.clone(),
                NativeModule {
                    module_name: name,
                    pkg,
                    is_root_pkg: pkg.pkg_root == cfg.root_pkg.pkg_root,
                },
            );
        }
    }
    // Deterministic order: root-package modules first, then dependencies, both by module name.
    let mut out: Vec<NativeModule<'a>> = modules.into_values().collect();
    out.sort_by(|a, b| {
        (!a.is_root_pkg, &a.module_name).cmp(&(!b.is_root_pkg, &b.module_name))
    });
    Ok(out)
}

/// Where a module's `.ir` may live: next to its `.olean` (Lake / turbo-lean / cone layout), or
/// under the package's `ir/` directory.
fn module_ir_candidates(pkg: &PackageConfig, module_name: &str) -> Vec<PathBuf> {
    let rel = module_name_to_rel_slash(module_name);
    let build = pkg.build_root();
    vec![
        build.join(&pkg.lean_lib_dir).join(format!("{rel}.ir")),
        build.join(&pkg.ir_dir).join(format!("{rel}.ir")),
    ]
}

/// Emit `.c` for a module that has no Lake `.c` yet, from its `.ir` via the toolchain's `leanir`
/// (zero re-elaboration of `.lean`), falling back to `lean -R <src> -c` when no `.ir` exists or
/// `leanir` refuses. Returns the path of the `.c` to compile. `write_into_pkg` selects whether the
/// `.c` lands in the package's `ir/` directory (root modules) or the caller's work dir.
fn ensure_module_c(
    cfg: &ProjectConfig,
    tools: &ToolchainExecutables,
    pkg: &PackageConfig,
    module_name: &str,
    work_dir: &Path,
    write_into_pkg: bool,
) -> Result<PathBuf> {
    let rel = module_name_to_rel_slash(module_name);
    let pkg_c = pkg.build_root().join(&pkg.ir_dir).join(format!("{rel}.c"));
    if pkg_c.is_file() {
        return Ok(pkg_c);
    }
    if let Some(parent) = pkg_c.parent() {
        fs::create_dir_all(parent)?;
    }
    let out_c = if write_into_pkg {
        pkg_c
    } else {
        let p = work_dir.join(format!("{}.c", rel.replace('/', "_")));
        if let Some(parent) = p.parent() {
            fs::create_dir_all(parent)?;
        }
        p
    };
    if out_c.is_file() {
        return Ok(out_c);
    }
    let src = pkg.pkg_src_dir().join(format!("{rel}.lean"));
    let (lean_path, _) = build_lean_search_path(cfg, false);
    if let Some(ir) = module_ir_candidates(pkg, module_name).into_iter().find(|p| p.is_file()) {
        // `{"name", "isModule", "imports": null, "importArts": {}, "dynlibs": [], "plugins": [],
        // "options": {}}` — the documented `leanir` setup document shape.
        let is_module = src
            .is_file()
            .then(|| {
                crate::module_builder::load_source_analysis_cached(&src)
                    .map(|a| a.header.is_module)
                    .unwrap_or(false)
            })
            .unwrap_or(false);
        let setup = work_dir.join(format!("{}.setup.json", rel.replace('/', "_")));
        fs::write(
            &setup,
            serde_json::json!({
                "name": module_name,
                "isModule": is_module,
                "imports": serde_json::Value::Null,
                "importArts": {},
                "dynlibs": [],
                "plugins": [],
                "options": {},
            })
            .to_string(),
        )?;
        let leanc_bin = tools.lean.parent().unwrap_or(Path::new("/usr/bin"));
        let leanc = leanc_bin.join("leanir");
        anyhow::ensure!(
            leanc.is_file(),
            "native link: toolchain `leanir` missing at `{}`",
            leanc.display()
        );
        let status = Command::new(&leanc)
            .arg(&setup)
            .arg(&ir)
            .arg(&out_c)
            .env("LEAN_PATH", &lean_path)
            .output()
            .with_context(|| format!("Failed to spawn `{}`", leanc.display()))?;
        if status.status.success() && out_c.is_file() {
            return Ok(out_c);
        }
        eprintln!(
            "[turbo-lean] native link: `leanir` failed for `{module_name}`; falling back to `lean -c`"
        );
        let _ = fs::remove_file(&out_c);
    }
    // Clean fallback: compile the module's `.lean` source straight to C.
    anyhow::ensure!(
        src.is_file(),
        "native link: module `{module_name}` has neither a Lake `.c`, a `.ir`, nor its source `{}`",
        src.display()
    );
    let status = Command::new(&tools.lean)
        .arg("-R")
        .arg(pkg.pkg_src_dir())
        .arg("-c")
        .arg(&out_c)
        .arg(&src)
        .env("LEAN_PATH", &lean_path)
        .output()
        .with_context(|| format!("Failed to spawn `{}`", tools.lean.display()))?;
    anyhow::ensure!(
        status.status.success() && out_c.is_file(),
        "native link: `lean -c` failed for `{module_name}`: {}",
        String::from_utf8_lossy(&status.stderr)
    );
    Ok(out_c)
}

/// Compile one `.c` into `<obj>` with the toolchain's `leanc` (`LEAN_CC` is honoured by `leanc`).
fn compile_object(
    tools: &ToolchainExecutables,
    c_path: &Path,
    obj_path: &Path,
    export_symbols: bool,
) -> Result<()> {
    if let Some(parent) = obj_path.parent() {
        fs::create_dir_all(parent)?;
    }
    let mut cmd = Command::new(&tools.leanc);
    cmd.arg("-c").arg("-O3").arg("-DNDEBUG").arg("-fPIC");
    if export_symbols || !cfg!(windows) {
        // Linux Lake always links the `.c.o.export` facet of every linked module; Windows
        // exports only interpreter-supporting executables (see `Lake/Build/Executable.lean`).
        cmd.arg("-DLEAN_EXPORTING");
    }
    cmd.arg("-o").arg(obj_path).arg(c_path);
    let out = cmd
        .output()
        .with_context(|| format!("Failed to spawn `{}`", tools.leanc.display()))?;
    anyhow::ensure!(
        out.status.success() && obj_path.is_file(),
        "native link: `leanc -c` failed for `{}`:\n{}",
        c_path.display(),
        String::from_utf8_lossy(&out.stderr)
    );
    Ok(())
}

/// Deterministic archive cache key of a dependency cone's native objects:
/// `blake3(toolchain_githash, pkg, leanc_flags, export_symbols_flag, sorted (mod, input blake3))`.
fn cone_archive_key(
    cfg: &ProjectConfig,
    pkg_key: &str,
    export_symbols: bool,
    inputs: &[(String, String)],
) -> String {    let mut h = blake3::Hasher::new();
    let mut put = |b: &[u8]| {
        h.update(&(b.len() as u64).to_le_bytes());
        h.update(b);
    };
    put(b"turbo-lean/cone-native-objects/v1");
    for part in [
        cfg.lean_githash.as_str(),
        pkg_key,
        LEANC_COMPILE_FLAGS,
        if export_symbols { "export" } else { "noexport" },
    ] {
        put(part.as_bytes());
    }
    for (m, d) in inputs {
        put(m.as_bytes());
        put(d.as_bytes());
    }
    h.finalize().to_hex().to_string()
}

/// The compile-input digest of one module: its `.ir` when the `.olean`'s cone/layout provides one
/// (`.c` is then derived from it), else the `.c` itself (compiled from source).
fn module_input_digest(pkg: &PackageConfig, module_name: &str, c_path: &Path) -> Result<String> {
    let rel = module_name_to_rel_slash(module_name);
    let ir = pkg
        .build_root()
        .join(&pkg.lean_lib_dir)
        .join(format!("{rel}.ir"));
    let src: PathBuf = if ir.is_file() { ir } else { c_path.to_path_buf() };
    let bytes = fs::read(&src)
        .with_context(|| format!("native link: cannot read `{}`", src.display()))?;
    Ok(blake3::hash(&bytes).to_hex().to_string())
}

/// Compile `(module, c)` pairs to their objects in parallel across `TURBO_LEAN_JOBS`-bounded
/// workers, stopping at the first failure.
fn compile_objects_parallel(
    tools: &ToolchainExecutables,
    compiled: &[(String, PathBuf)],
    obj_list: &[(String, PathBuf)],
    export_symbols: bool,
) -> Result<()> {
    debug_assert_eq!(compiled.len(), obj_list.len());
    let workers = super::standalone_recheck_worker_count(obj_list.len());
    if workers <= 1 || obj_list.len() <= 1 {
        for ((_, c), (_, o)) in compiled.iter().zip(obj_list.iter()) {
            compile_object(tools, c, o, export_symbols)?;
        }
        return Ok(());
    }
    let next = std::sync::atomic::AtomicUsize::new(0);
    let first_err: std::sync::Mutex<Option<anyhow::Error>> = std::sync::Mutex::new(None);
    std::thread::scope(|s| {
        for _ in 0..workers {
            s.spawn(|| loop {
                if first_err.lock().unwrap().is_some() {
                    break;
                }
                let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                let Some(((name, c), (_, o))) = compiled.get(i).zip(obj_list.get(i)) else {
                    break;
                };
                if let Err(e) = compile_object(tools, c, o, export_symbols) {
                    let mut guard = first_err.lock().unwrap();
                    if guard.is_none() {
                        *guard = Some(e.context(format!("native link: compiling `{name}`")));
                    }
                    break;
                }
            });
        }
    });
    match first_err.into_inner().unwrap() {
        Some(e) => Err(e),
        None => Ok(()),
    }
}

/// Build (or reuse from cache) `libdepcone_<pkg>_<key16>.a` for one dependency package's modules.
/// Provision the dependency package's module `.c` inputs and compute the deterministic archive
/// plan: `(pkg_key, key16, compiled (module, .c) pairs)`. The key binds every compile input, so
/// the caller can consult the local archive cache / CAS mirror before building.
fn plan_dep_cone_archive(
    cfg: &ProjectConfig,
    tools: &ToolchainExecutables,
    pkg: &PackageConfig,
    mods: &[NativeModule<'_>],
    export_symbols: bool,
    work_dir: &Path,
) -> Result<(String, String, Vec<(String, PathBuf)>)> {
    let module_work = work_dir.join("c");
    let mut compiled: Vec<(String, PathBuf)> = Vec::with_capacity(mods.len());
    for m in mods {
        let c = ensure_module_c(cfg, tools, pkg, &m.module_name, &module_work, false)
            .with_context(|| format!("native link: cannot provision `.c` of `{}`", m.module_name))?;
        compiled.push((m.module_name.clone(), c));
    }
    let mut inputs: Vec<(String, String)> = Vec::with_capacity(compiled.len());
    for (name, c) in &compiled {
        inputs.push((name.clone(), module_input_digest(pkg, name, c)?));
    }
    inputs.sort();
    let pkg_key = sanitize_archive_pkg_name(&pkg.base_name);
    let key = cone_archive_key(cfg, &pkg_key, export_symbols, &inputs);
    Ok((pkg_key, key[..16].to_string(), compiled))
}

/// Compile and pack `libdepcone_<pkg>_<key16>.a` from the planned module `.c` inputs.
fn build_dep_cone_archive(
    tools: &ToolchainExecutables,
    pkg_key: &str,
    key16: &str,
    compiled: &[(String, PathBuf)],
    export_symbols: bool,
    work_dir: &Path,
) -> Result<PathBuf> {
    let cone_dir = turbo_home().join(CONE_NATIVE_DIR);
    let archive = cone_dir.join(format!("libdepcone_{pkg_key}_{key16}.a"));
    // Objects go into a per-key work dir; the response file keeps `ARG_MAX` bounded.
    let obj_dir = work_dir.join("o").join(key16);
    let obj_list: Vec<(String, PathBuf)> = compiled
        .iter()
        .map(|(name, _c)| {
            let rel = module_name_to_rel_slash(name);
            (name.clone(), obj_dir.join(format!("{}.c.o", rel.replace('/', "_"))))
        })
        .collect();
    compile_objects_parallel(tools, compiled, &obj_list, export_symbols)?;
    let ar = tools
        .lean
        .parent()
        .map(|bin| bin.join("llvm-ar"))
        .filter(|p| p.is_file())
        .ok_or_else(|| anyhow::anyhow!("native link: toolchain `llvm-ar` missing"))?;
    fs::create_dir_all(&cone_dir)?;
    let staged = cone_dir.join(format!(
        ".libdepcone_{pkg_key}_{key16}.staging-{}",
        std::process::id()
    ));
    let _ = fs::remove_file(&staged);
    let objs_rsp = obj_dir.join("objs.rsp");
    fs::write(
        &objs_rsp,
        obj_list
            .iter()
            .map(|(_, o)| o.display().to_string())
            .collect::<Vec<_>>()
            .join("\n"),
    )?;
    let out = Command::new(&ar)
        .arg("rcs")
        .arg(&staged)
        .arg(format!("@{}", objs_rsp.display()))
        .output()
        .with_context(|| format!("Failed to spawn `{}`", ar.display()))?;
    anyhow::ensure!(
        out.status.success(),
        "native link: `llvm-ar rcs {}` failed:\n{}",
        staged.display(),
        String::from_utf8_lossy(&out.stderr)
    );
    fs::rename(&staged, &archive)
        .with_context(|| format!("native link: cannot install `{}`", archive.display()))?;
    Ok(archive)
}

/// Collect declared `extern_lib` static archives; a missing archive fails with a clear message
/// (native linking never runs Lake recipes).
fn collect_extern_lib_archives(cfg: &ProjectConfig) -> Result<Vec<PathBuf>> {
    let mut out = Vec::new();
    for pkg in std::iter::once(&cfg.root_pkg).chain(cfg.dep_pkgs.iter()) {
        for el in &pkg.extern_libs {
            anyhow::ensure!(
                !el.is_dynamic_recipe,
                "native link: extern_lib `{}` of `{}` uses a dynamic recipe, which native linking cannot build",
                el.name,
                pkg.name
            );
            let path = el
                .static_artifact_path
                .clone()
                .unwrap_or_else(|| pkg.build_root().join("lib").join(format!("lib{}.a", el.name)));
            anyhow::ensure!(
                path.is_file(),
                "native link: extern_lib `{}` of `{}` is not built (expected `{}`); build it once with `lake build {name}.static` or drop the target",
                el.name,
                pkg.name,
                path.display(),
                name = el.name
            );
            if let Some(expected) = &el.static_artifact_blake3 {
                if !expected.is_empty() {
                    let bytes = fs::read(&path)?;
                    anyhow::ensure!(
                        blake3::hash(&bytes).to_hex().as_str() == expected,
                        "native link: extern_lib `{}` archive `{}` does not match its declared BLAKE3",
                        el.name,
                        path.display()
                    );
                }
            }
            out.push(path);
        }
    }
    out.sort();
    out.dedup();
    Ok(out)
}

/// Optional `lean-native` hook: attempt `<lean-native> build-exe --backend=hybrid`; any failure is
/// a recorded note and a clean fail-open to the stock `.c.o` link (interpreter-supporting
/// executables must always link reliably).
fn try_lean_native_lowering(bin: &Path, exe_name: &str, work_dir: &Path) -> Option<String> {
    let out = Command::new(bin)
        .arg("build-exe")
        .arg("--backend=hybrid")
        .env("TURBO_LEAN_EXE_NAME", exe_name)
        .current_dir(work_dir)
        .output();
    match out {
        Ok(o) if o.status.success() => None,
        Ok(o) => Some(format!(
            "`lean-native build-exe --backend=hybrid` exited with {}: {}",
            o.status,
            String::from_utf8_lossy(&o.stderr).trim()
        )),
        Err(e) => Some(format!("cannot spawn `{}`: {e}", bin.display())),
    }
}

/// Best-effort CAS mirror of a built cone archive (`TURBO_LEAN_CAS_CONE_NATIVE=1`).
fn mirror_archive_over_cas(canon_dir: &Path, key16: &str, archive: &Path) {
    let artifact_key = format!("cone-native-{key16}");
    if let Err(e) =
        crate::cache_sync::artifact_try_push(canon_dir, None, None, &artifact_key, archive)
    {
        eprintln!("[turbo-lean] native link: CAS mirror push of `{artifact_key}` failed: {e:#}");
    }
}

fn pull_archive_over_cas(canon_dir: &Path, key16: &str, archive: &Path) -> bool {
    let artifact_key = format!("cone-native-{key16}");
    match crate::cache_sync::artifact_try_pull(canon_dir, None, None, &artifact_key, archive) {
        Ok(true) => true,
        Ok(false) => false,
        Err(e) => {
            eprintln!("[turbo-lean] native link: CAS mirror pull of `{artifact_key}` failed: {e:#}");
            false
        }
    }
}

/// Compile the root package's objects of the closure; the exe root object comes first so `main`
/// and `initialize_<Root>` are unconditionally pulled in.
fn compile_root_objects(
    cfg: &ProjectConfig,
    tools: &ToolchainExecutables,
    root_mods: &[NativeModule<'_>],
    exe_root: &str,
    export_symbols: bool,
) -> Result<Vec<PathBuf>> {
    let work_root = turbo_home().join("root-native");
    let mut objs: Vec<(String, PathBuf)> = Vec::with_capacity(root_mods.len());
    for m in root_mods {
        let pkg = m.pkg;
        let rel = module_name_to_rel_slash(&m.module_name);
        let obj = pkg.build_root().join(&pkg.ir_dir).join(format!("{rel}.c.o"));
        let c = ensure_module_c(cfg, tools, pkg, &m.module_name, &work_root, true)
            .with_context(|| format!("native link: cannot provision root `.c` of `{}`", m.module_name))?;
        // Recompile when the object is missing or older than its `.c` source.
        let stale = match (fs::symlink_metadata(&obj), fs::symlink_metadata(&c)) {
            (Ok(o), Ok(c)) => o
                .modified()
                .ok()
                .zip(c.modified().ok())
                .is_none_or(|(o, c)| o < c),
            _ => true,
        };
        if stale {
            compile_object(tools, &c, &obj, export_symbols)
                .with_context(|| format!("native link: compiling root module `{}`", m.module_name))?;
        }
        objs.push((m.module_name.clone(), obj));
    }
    objs.sort_by(|(a, _), (b, _)| (a != exe_root, a).cmp(&(b != exe_root, b)));
    Ok(objs.into_iter().map(|(_, o)| o).collect())
}

/// Link every target in `exe_targets` natively (zero `lake` subprocesses).
pub(super) fn link_executables_native(
    canon_dir: &Path,
    cfg: &ProjectConfig,
    exe_targets: &[ResolvedExeLinkTarget],
) -> Result<()> {
    if exe_targets.is_empty() {
        return Ok(());
    }
    let tools = ToolchainExecutables::resolve(canon_dir, &cfg.toolchain)
        .context("native link: cannot resolve toolchain executables")?;
    let export_symbols = true;
    let work_root = turbo_home().join("root-native");
    fs::create_dir_all(&work_root)?;
    let mut pending_cas: Vec<(String, PathBuf)> = Vec::new();
    for target in exe_targets {
        let Some((pkg, exe)) = find_resolved_exe_cfg(cfg, target) else {
            anyhow::bail!("native link: cannot resolve `{}`", target.lake_spec);
        };
        let unsupported = exe
            .link_unsupported
            .as_ref()
            .or(exe.native_unsupported.as_ref())
            .map(|w| w.clone())
            .or_else(|| pkg.precompile_modules.then(|| "precompile_modules".to_string()));
        anyhow::ensure!(
            unsupported.is_none(),
            "native link: `{}` cannot be linked natively ({}); build it with Lake instead",
            target.lake_spec,
            unsupported.unwrap_or_default()
        );
        let rel_root = module_name_to_rel_slash(&exe.root);
        let root_olean = pkg
            .build_root()
            .join(&pkg.lean_lib_dir)
            .join(format!("{rel_root}.olean"));
        anyhow::ensure!(
            root_olean.is_file(),
            "native link: executable root `{}` has no `.olean` at `{}`; build the workspace first",
            exe.root,
            root_olean.display()
        );
        let closure = olean_import_closure(cfg, &root_olean)?;
        anyhow::ensure!(
            closure.iter().any(|m| m.module_name == exe.root && m.is_root_pkg),
            "native link: exe root `{}` missing from the import closure of `{}`",
            exe.root,
            target.lake_spec
        );
        let mut root_mods: Vec<NativeModule<'_>> = Vec::new();
        let mut dep_mods: BTreeMap<PathBuf, Vec<NativeModule<'_>>> = BTreeMap::new();
        for m in closure {
            if m.is_root_pkg {
                root_mods.push(m);
            } else {
                dep_mods.entry(m.pkg.pkg_root.clone()).or_default().push(m);
            }
        }
        // (d) Optional `lean-native` hybrid lowering: fail-open to the stock `.c.o` link.
        if let Some(bin) = lean_native_bin().filter(|_| !exe.support_interpreter) {
            if let Some(note) = try_lean_native_lowering(&bin, &exe.name, &work_root) {
                eprintln!(
                    "[turbo-lean] native link: `lean-native` note for `{}`: {note}; linking standard `.c.o`",
                    target.lake_spec
                );
            }
        }
        // (c) Dependency cone object archives, cached under ${TURBO_LEAN_HOME}/cone-native/.
        let mut archives: Vec<PathBuf> = Vec::new();
        for (_, mut mods) in dep_mods {
            mods.sort_by(|a, b| a.module_name.cmp(&b.module_name));
            let dep_pkg = mods[0].pkg;
            let (pkg_key, key16, compiled) =
                plan_dep_cone_archive(cfg, &tools, dep_pkg, &mods, export_symbols, &work_root)?;
            let cone_dir = turbo_home().join(CONE_NATIVE_DIR);
            let archive = cone_dir.join(format!("libdepcone_{pkg_key}_{key16}.a"));
            if !(archive.is_file() && fs::metadata(&archive).is_ok_and(|m| m.len() > 0)) {
                let pulled = cas_cone_native_enabled()
                    && pull_archive_over_cas(canon_dir, &key16, &archive)
                    && archive.is_file();
                if !pulled {
                    build_dep_cone_archive(&tools, &pkg_key, &key16, &compiled, export_symbols, &work_root)?;
                    if cas_cone_native_enabled() {
                        pending_cas.push((key16.clone(), archive.clone()));
                    }
                }
            }
            archives.push(archive);
        }
        // (d) Root package objects under `<root_build>/ir/`.
        let root_objs = compile_root_objects(cfg, &tools, &root_mods, &exe.root, export_symbols)?;
        // (e) extern_lib static archives.
        let extern_archives = collect_extern_lib_archives(cfg)?;
        // (f) Link via a `@link.rsp` response file (never exceeds `ARG_MAX`).
        let bin_path = clean_abs(&target.binary_path);
        if let Some(parent) = bin_path.parent() {
            fs::create_dir_all(parent)?;
        }
        let rsp_path = work_root.join(format!(
            "link-{}-{}.rsp",
            sanitize_archive_pkg_name(&exe.name),
            std::process::id()
        ));
        let mut rsp = String::new();
        for o in &root_objs {
            rsp.push_str(&o.display().to_string());
            rsp.push('\n');
        }
        if !archives.is_empty() || !extern_archives.is_empty() {
            rsp.push_str("-Wl,--start-group\n");
            for a in archives.iter().chain(extern_archives.iter()) {
                rsp.push_str(&a.display().to_string());
                rsp.push('\n');
            }
            rsp.push_str("-Wl,--end-group\n");
        }
        if exe.support_interpreter && !cfg!(windows) {
            // `Lake/Build/Executable.lean` `exeOnlyLinkArgs` (non-Windows, supportInterpreter):
            // `-rdynamic`. The shared Lean runtime is linked by `leanc` itself.
            rsp.push_str("-rdynamic\n");
        }
        fs::write(&rsp_path, rsp)?;
        let staged_bin = work_root.join(format!(
            "stage-{}-{}{}",
            sanitize_archive_pkg_name(&exe.name),
            std::process::id(),
            std::env::consts::EXE_SUFFIX
        ));
        let _ = fs::remove_file(&staged_bin);
        let out = Command::new(&tools.leanc)
            .arg("-o")
            .arg(&staged_bin)
            .arg(format!("@{}", rsp_path.display()))
            .output()
            .with_context(|| format!("Failed to spawn `{}`", tools.leanc.display()))?;
        anyhow::ensure!(
            out.status.success() && staged_bin.is_file(),
            "native link: `leanc` failed to link `{}`:\n{}\n(response file: {})",
            target.lake_spec,
            String::from_utf8_lossy(&out.stderr),
            rsp_path.display()
        );
        let _ = fs::remove_file(&bin_path);
        fs::rename(&staged_bin, &bin_path)
            .with_context(|| format!("native link: cannot install `{}`", bin_path.display()))?;
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let mut perms = fs::metadata(&bin_path)?.permissions();
            perms.set_mode(0o755);
            fs::set_permissions(&bin_path, perms)?;
        }
    }
    for (key16, archive) in pending_cas {
        mirror_archive_over_cas(canon_dir, &key16, &archive);
    }
    Ok(())
}

fn clean_abs(p: &Path) -> PathBuf {
    p.components()
        .filter(|c| !matches!(c, std::path::Component::CurDir))
        .fold(PathBuf::new(), |mut acc, c| {
            acc.push(c.as_os_str());
            acc
        })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// §2.c: `leanir <setup.json> <Mod.ir> <Mod.c>` with the documented setup document emits C
    /// from a toolchain `.ir` without re-elaborating any `.lean` (against the active toolchain).
    #[test]
    fn leanir_emits_c_from_ir_without_reelaboration() {
        let prefix = Command::new("lean")
            .arg("--print-prefix")
            .output()
            .expect("spawn lean");
        assert!(prefix.status.success(), "`lean --print-prefix` failed");
        let prefix = PathBuf::from(String::from_utf8_lossy(&prefix.stdout).trim());
        let lib = prefix.join("lib").join("lean");
        let leanc = prefix.join("bin").join("leanir");
        if !leanc.is_file() {
            eprintln!("skipping: no `leanir` in the active toolchain");
            return;
        }
        // Any top-level `<Mod>.ir` with a matching `<Mod>.olean` (so `leanir` resolves imports).
        // Both are copied into a private work dir: `leanir` writes an `<input>.ir.sig` cache file
        // next to its input, and the toolchain directory may be read-only.
        let ir = fs::read_dir(&lib)
            .expect("toolchain lib dir")
            .flatten()
            .filter(|e| e.path().extension().is_some_and(|x| x == "ir"))
            .map(|e| e.path())
            .filter(|p| p.with_extension("olean").is_file())
            .min_by_key(|p| fs::metadata(p).map(|m| m.len()).unwrap_or(u64::MAX))
            .expect("toolchain ships at least one `.ir`");
        let module = ir.file_stem().unwrap().to_string_lossy().into_owned();
        let work = std::env::temp_dir().join(format!(
            "turbo_leanc_it_{}_{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map(|d| d.subsec_nanos())
                .unwrap_or(0)
        ));
        fs::create_dir_all(&work).unwrap();
        // Copy only the `.ir` into the private work dir: `leanir` writes its `<input>.ir.sig`
        // cache next to the input (the toolchain dir may be read-only), while imports resolve
        // against the pristine toolchain library like in a real workspace link.
        let ir_copy = work.join(format!("{module}.ir"));
        fs::copy(&ir, &ir_copy).unwrap();
        let setup = work.join("setup.json");
        fs::write(
            &setup,
            serde_json::json!({
                "name": module,
                "isModule": false,
                "imports": serde_json::Value::Null,
                "importArts": {},
                "dynlibs": [],
                "plugins": [],
                "options": {},
            })
            .to_string(),
        )
        .unwrap();
        let out_c = work.join("out.c");
        let lean_path = std::env::join_paths([work.clone(), lib.clone()]).unwrap();
        let out = Command::new(&leanc)
            .arg(&setup)
            .arg(&ir_copy)
            .arg(&out_c)
            .env("LEAN_PATH", &lean_path)
            .output()
            .expect("spawn leanc");
        assert!(
            out.status.success() && out_c.is_file() && fs::metadata(&out_c).map(|m| m.len() > 0).unwrap_or(false),
            "leanir failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let _ = fs::remove_dir_all(&work);
    }
}
