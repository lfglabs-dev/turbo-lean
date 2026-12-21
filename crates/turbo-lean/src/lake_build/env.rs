use anyhow::{Context, Result};
use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};

use crate::db::TurboStore;
use crate::module_builder::SearchPathVar;
use crate::splitter;

use super::*;

pub(crate) fn find_project_root(start: &Path) -> PathBuf {
    let mut cur = if start.is_file() {
        start
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."))
            .to_path_buf()
    } else if start.as_os_str().is_empty() {
        PathBuf::from(".")
    } else {
        start.to_path_buf()
    };
    if let Ok(canon) = cur.canonicalize() {
        cur = canon;
    }
    let mut dir = cur.as_path();
    loop {
        if dir.join("lean-toolchain").exists()
            || dir.join("lakefile.lean").exists()
            || dir.join("lakefile.toml").exists()
            || dir.join("lake-manifest.json").exists()
        {
            return dir.to_path_buf();
        }
        match dir.parent() {
            Some(parent) if parent != dir && !parent.as_os_str().is_empty() => dir = parent,
            _ => break,
        }
    }
    cur
}

pub(crate) fn detect_toolchain(project_dir: &Path) -> String {
    let tc_file = project_dir.join("lean-toolchain");
    if let Ok(s) = fs::read_to_string(&tc_file) {
        return s.trim().to_string();
    }
    let root = find_project_root(project_dir);
    let root_tc = root.join("lean-toolchain");
    if let Ok(s) = fs::read_to_string(&root_tc) {
        return s.trim().to_string();
    }
    "leanprover/lean4:v4.36.0".to_string()
}

/// A project dir that went through the one derivation rule (`absolute_project_dir`):
/// absolute (anchor-joined when it arrived relative), canonicalized when the dir can be
/// walked, representable as search-path entries (no `:`, valid UTF-8), and never empty.
/// The field is private and `absolute_project_dir` is the only constructor, so a raw or
/// re-spelled dir cannot reach a consumer that takes this type: the rule runs once per
/// request, at the boundary that mints it, and the key, the spawn and the collector all
/// read that one spelling. Reading the path is not the hazard; constructing one unproven
/// is.
#[derive(Clone, Debug)]
pub(crate) struct ProjectDir(PathBuf);

impl ProjectDir {
    pub(crate) fn as_path(&self) -> &Path {
        &self.0
    }
}

impl AsRef<Path> for ProjectDir {
    fn as_ref(&self) -> &Path {
        &self.0
    }
}

impl std::ops::Deref for ProjectDir {
    type Target = Path;
    fn deref(&self) -> &Path {
        &self.0
    }
}

/// The one project-dir front door, and the only `ProjectDir` constructor. Every Lake-env
/// entry and cache key derives from its result, so it must be absolute before anything is
/// cached or served: a relative entry is checked against one dir and resolved by Lean
/// against another. A relative dir is anchored on the caller-cwd base (fail closed with no
/// base), then canonicalized when possible; keys derive through the same rule, so two cwds
/// never share a key over different stored values.
pub(crate) fn absolute_project_dir(project_dir: &Path) -> Result<ProjectDir> {
    // An empty path names no project: `cwd.join("")` would adopt the cwd as the project.
    anyhow::ensure!(
        !project_dir.as_os_str().is_empty(),
        "project dir is empty: no Lake environment can be resolved for it"
    );
    // One anchor base per request (the `caller_env` rule): the scoped caller's cwd under a
    // daemon serve, the process cwd otherwise, none in an unscoped daemon. The join
    // precedes `canonicalize`, which would resolve against the daemon's own cwd.
    let anchored: std::borrow::Cow<'_, Path> = if project_dir.is_absolute() {
        std::borrow::Cow::Borrowed(project_dir)
    } else {
        // Both no-base shapes (Ok(None), Err) carry the "no absolute Lake env" context.
        let base = crate::module_builder::default_lean_path_anchor_cwd()
            .and_then(|b| b.context("no caller cwd is in scope (an unscoped daemon, or a request that carried none)"))
            .with_context(|| {
                format!(
                    "project dir `{}` is relative and no caller cwd can anchor it, so no absolute Lake env can be built",
                    project_dir.display()
                )
            })?;
        std::borrow::Cow::Owned(base.join(project_dir))
    };
    let p = match anchored.canonicalize() {
        Ok(p) => p,
        // Absolute either way: keep the uncanonicalized spelling of a dir that cannot be
        // walked.
        Err(_) => anchored.into_owned(),
    };
    ensure_project_dir_representable(&p)?;
    Ok(ProjectDir(p))
}

/// Fail up front on a project path that cannot be represented as search-path entries: a
/// `:` in the path or non-UTF-8 bytes. Every entry derives from it and both consumers
/// split on `:`, so such a project could never import or load from its own build dirs.
/// `;` passes: Lean tolerates it, and only the `LD_LIBRARY_PATH` pushes drop such entries
/// (the lake-entry rule's per-variable separators).
fn ensure_project_dir_representable(p: &Path) -> Result<()> {
    anyhow::ensure!(
        !p.to_string_lossy().contains(':'),
        "project dir `{}` contains `:`, a path-list separator (both LEAN_PATH and \
         LD_LIBRARY_PATH split on it), so search-path entries under it cannot work; use a \
         project path without `:`",
        p.display()
    );
    // Non-UTF-8 bytes: no entry under the dir could be represented, and the declared-dir
    // skip is meant for package-level names only.
    anyhow::ensure!(
        p.to_str().is_some(),
        "project dir `{}` is not valid UTF-8, and every LEAN_PATH and LD_LIBRARY_PATH \
         entry derives from it, so no entry under it can be represented; use a UTF-8 \
         project path",
        p.display()
    );
    Ok(())
}

/// A `lake_env_cache` key cut from a `ProjectDir` through the one derivation
/// (`TurboStore::compute_lake_env_key`: the build epoch, the dir and its four config
/// files). Buildable only from a `ProjectDir`, so a key and the raw spelling of another
/// cwd's dir cannot name one row two ways on the resolver side: its row read and its heal
/// (`read_lake_env_row`, `heal_lake_env_row`) take a `LakeEnvKey` and a `ProjectDir`. The
/// store's own key parameters stay `&str` (`as_str`), and so does the derivation it wraps,
/// so a raw key is still spellable in the store layer; the guarantee is the resolvers'.
pub(crate) struct LakeEnvKey(String);

impl LakeEnvKey {
    pub(crate) fn for_dir(dir: &ProjectDir) -> Self {
        Self(TurboStore::compute_lake_env_key(dir.as_path()))
    }
    /// Test-only: a key under a hand-picked name, for planting rows the derivation would
    /// never name.
    #[cfg(test)]
    pub(crate) fn from_raw_for_tests(raw: &str) -> Self {
        Self(raw.to_string())
    }
    pub(crate) fn as_str(&self) -> &str {
        &self.0
    }
}

/// Test-only: the raw spawn without a serve, for tests that pin the cache form itself
/// (the contract lives on `spawn_lake_env_with_pairs`). It mints the dir it is handed, so
/// tests reach the spawn the way a resolver does.
#[cfg(test)]
pub(crate) fn spawn_lake_env(project_dir: &Path) -> Result<HashMap<String, String>> {
    Ok(spawn_lake_env_with_pairs(&absolute_project_dir(project_dir)?)?.map)
}

/// A spawned map, the validated `(path, entry)` pairs its construction produced, and
/// whether it may be persisted.
struct SpawnedLakeEnv {
    map: HashMap<String, String>,
    pairs: Vec<(PathBuf, String)>,
    /// False when a declared dir was skipped. The skip warning promises a hard failure
    /// once the dir exists, and a persisted row's key does not change when the dir is
    /// fetched or built, so such a spawn is served but never persisted: the next resolve
    /// re-spawns and the hard arm runs.
    cacheable: bool,
}

impl SpawnedLakeEnv {
    /// The spawn-side `ValidatedLakeEnv` producer: `map` and `pairs` were built together,
    /// so the tie holds by construction. `cacheable` is read by name before the spawn is
    /// consumed, so it is not returned here.
    fn into_validated(self) -> ValidatedLakeEnv {
        ValidatedLakeEnv {
            map: self.map,
            pairs: self.pairs,
        }
    }
}

/// Build a project's Lake env in its cache form: absolute, tool-derived entries only, with
/// no per-process value (no caller `LEAN_PATH`, no inherited `LD_LIBRARY_PATH`), so every
/// row and shm copy made from it can be shared; a serve appends the per-process halves.
/// `LEAN_PATH` entries are validated as the map is built, and the `(path, entry)` pairs
/// ride along so the serve that follows never re-walks them.
fn spawn_lake_env_with_pairs(canon_proj: &ProjectDir) -> Result<SpawnedLakeEnv> {
    // No caller read here: the spawn does not depend on the caller's LEAN_PATH, so the one
    // caller read stays in the wrappers.
    let tc = detect_toolchain(canon_proj);
    let tools = crate::module_builder::ToolchainExecutables::resolve(canon_proj, &tc)?;
    let tc_root = tools
        .lean
        .parent()
        .and_then(Path::parent)
        .context("Missing toolchain prefix")?;
    let tc_lib_lean = tc_root.join("lib/lean");
    let tc_lib = tc_root.join("lib");

    let mut lean_path_parts = Vec::new();
    // The collector validated each entry as it collected it; a skipped declared dir makes
    // the spawn uncacheable (`SpawnedLakeEnv::cacheable`).
    let CollectedLeanLibDirs {
        dirs: collected,
        skipped_declared,
    } = collect_project_lean_lib_dirs_with_skips(canon_proj)?;
    for (_, s) in collected {
        if !lean_path_parts.contains(&s) {
            lean_path_parts.push(s);
        }
    }
    let mut ld_parts = Vec::new();
    // Native-library dirs derive from the same resolved build root as each package's
    // LEAN_PATH entry (`resolve_package_ld_dirs`, the module-compile builder's pair), so a
    // custom `buildDir` cannot split a package's oleans from its native code. The project's
    // default-layout dir follows its configured ones, as the collector keeps the default
    // `.lake/build/lib/lean` beside the configured lean-lib dir.
    for dir in crate::module_builder::resolve_package_ld_dirs(canon_proj, None) {
        push_declared_ld(&mut ld_parts, &dir);
    }
    push_declared_ld(&mut ld_parts, &canon_proj.join(".lake/build/lib"));
    // Declared packages push before the scan of unlisted folders, in the LEAN_PATH
    // collector's order: the loader takes the first dir that holds a name, so a stale
    // unlisted folder must not shadow a declared dependency's library (oleans from one,
    // native code from the other). The skip set gives each dir one disposition per
    // variable; the hard failure for an unrepresentable declared package stays the
    // LEAN_PATH side's.
    let manifest_pkgs: Vec<_> = crate::module_builder::parse_lake_manifest(canon_proj, false)
        .map(|(_, pkgs, _)| pkgs)
        .unwrap_or_default();
    let manifest_dirs: std::collections::HashSet<PathBuf> = manifest_pkgs
        .iter()
        .map(|mp| mp.dir.canonicalize().unwrap_or_else(|_| mp.dir.clone()))
        .collect();
    for mp in manifest_pkgs {
        let pkg_root = mp.dir.canonicalize().unwrap_or(mp.dir);
        // No existence gate, as on the LEAN_PATH side: the key does not change when the
        // packages build, and the loader ignores a nonexistent entry until it is built.
        for pkg_lib in
            crate::module_builder::resolve_package_ld_dirs(&pkg_root, mp.config_file.as_deref())
        {
            push_declared_ld(&mut ld_parts, &pkg_lib);
        }
    }
    let pkgs_dir = canon_proj.join(".lake").join("packages");
    if let Ok(entries) = fs::read_dir(&pkgs_dir) {
        let mut pkg_dirs: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
        pkg_dirs.sort();
        for pkg_dir in pkg_dirs {
            if manifest_dirs.contains(&pkg_dir.canonicalize().unwrap_or_else(|_| pkg_dir.clone()))
            {
                continue;
            }
            // Each folder's dirs come from its own build root, the root the LEAN_PATH scan
            // reads (`resolve_package_lean_lib_dir`), with an existence gate. The folder set
            // is narrower: this reads `.lake/packages` only and skips manifest packages,
            // while the LEAN_PATH collector also reads the root's configured `packagesDir`
            // when no manifest resolves.
            for pkg_lib in crate::module_builder::resolve_package_ld_dirs(&pkg_dir, None) {
                if !pkg_lib.is_dir() {
                    continue;
                }
                // A scan-only folder drops through the declared pushes' best-effort arm
                // (`checked_ld_dir_entry`). The LD rule is deliberately weaker than the
                // LEAN_PATH scan's: the loader resolves symlinks itself, so a valid name
                // linked into a non-UTF-8 target stays usable here.
                if let Some(s) = crate::module_builder::checked_ld_dir_entry(
                    &pkg_lib,
                    "the .lake/packages scan",
                ) {
                    if !ld_parts.contains(&s) {
                        ld_parts.push(s);
                    }
                }
            }
        }
    }
    // The toolchain's dirs take the arms every toolchain-append site shares
    // (`checked_toolchain_search_entries`): its `lib/lean` the hard LEAN_PATH arm, so a bad
    // root fails here with the dir named, and its `lib/lean` and `lib` the best-effort LD arm.
    let (tc_lean_path, tc_ld) = crate::module_builder::checked_toolchain_search_entries(
        &tc_lib_lean,
        &tc_lib,
        "a Lake env",
    )?;
    // The hard arm answers `None` only for an empty conversion, which `lib/lean` under the
    // toolchain root never is; it has no absent-skip (that wrapper is the module builder's).
    // A LEAN_PATH without the toolchain entry would still be cached under a key that never
    // changes, so a `None` fails the spawn with the dir named instead.
    let tc_lean_path = tc_lean_path.with_context(|| {
        format!(
            "`{}` cannot be a LEAN_PATH entry: the toolchain entry converted to nothing",
            tc_lib_lean.display()
        )
    })?;
    lean_path_parts.push(tc_lean_path);
    for s in tc_ld {
        if !ld_parts.contains(&s) {
            ld_parts.push(s);
        }
    }
    // The inherited LD_LIBRARY_PATH is per process, so it stays out of the cached map;
    // `ValidatedLakeEnv::into_served` appends it on every serve.

    let mut env_map = HashMap::new();
    env_map.insert("LEAN_PATH".to_string(), lean_path_parts.join(":"));
    env_map.insert(
        "LEAN_SRC_PATH".to_string(),
        format!("{}:{}/src/lean", canon_proj.display(), tc_root.display()),
    );
    env_map.insert("LD_LIBRARY_PATH".to_string(), ld_parts.join(":"));
    tools.apply_env(&mut env_map);
    // Backstop for the absolute-entries contract: callers cache this map as is. The pairs
    // collected here are the validated view the serve reuses.
    let mut pairs = Vec::new();
    for p in
        crate::module_builder::split_lean_path_entries(std::ffi::OsStr::new(&env_map["LEAN_PATH"]))
    {
        let s = p
            .to_str()
            .map(str::to_owned)
            .ok_or_else(|| anyhow::anyhow!("non-UTF8 LEAN_PATH is unsupported"))?;
        if let Some(e) = crate::module_builder::lake_env_entry_error(&s, SearchPathVar::LeanPath) {
            anyhow::bail!("{}", e.describe(&s, SearchPathVar::LeanPath));
        }
        pairs.push((p, s));
    }
    Ok(SpawnedLakeEnv {
        map: env_map,
        pairs,
        // The flip happens HERE, once, under its field name: the collector reports
        // "skipped", the caches want "cacheable".
        cacheable: !skipped_declared,
    })
}

/// Spawn a project's Lake env and serve it from the spawn's own validated pairs, so nothing
/// is re-walked or trusted on assumption; a bad caller `LEAN_PATH` propagates as an error.
pub(crate) fn spawn_and_serve_lake_env(project_dir: &Path) -> Result<HashMap<String, String>> {
    let caller_lp = crate::module_builder::caller_lean_path_utf8()?;
    let canon_dir = absolute_project_dir(project_dir)?;
    let venv = spawn_lake_env_with_pairs(&canon_dir)?.into_validated();
    venv.into_served(caller_lp.as_deref())
}

/// The caller-merge half of a serve: fold the caller's `LEAN_PATH` into the env's,
/// reusing the validated `(path, entry)` pairs instead of re-walking the project entries.
/// The caller value is resolved ONCE by the caller and passed in, so one serve cannot read
/// the environment twice and act on two different values.
fn merge_caller_lean_path_entries(
    env_map: &mut HashMap<String, String>,
    project_pairs: &[(PathBuf, String)],
    caller_lp: Option<&str>,
) -> Result<()> {
    let Some(caller_lp) = caller_lp else {
        return Ok(());
    };
    let caller_dirs: Vec<PathBuf> =
        crate::module_builder::split_lean_path_entries(std::ffi::OsStr::new(caller_lp)).collect();
    if caller_dirs.is_empty() {
        return Ok(());
    }
    let tc_lib = env_map.get("LEAN").map(PathBuf::from).and_then(|b| b.parent()?.parent().map(|r| r.join("lib/lean")));
    let (mut merged, mut tc_tail) = (Vec::new(), Vec::new());
    let push_unique = |dst: &mut Vec<String>, s: String| {
        if !dst.contains(&s) {
            dst.push(s);
        }
    };
    for (anchored, s) in project_pairs {
        let dst = if tc_lib.as_deref().is_some_and(|tc| crate::zygote::is_toolchain_dir_match(anchored, Some(tc))) {
            &mut tc_tail
        } else {
            &mut merged
        };
        push_unique(dst, s.clone());
    }
    // One base read, tolerating a missing cwd: an all-absolute caller LEAN_PATH must merge
    // under a deleted cwd the way the project half already survives one; only a relative
    // caller entry still needs the base, and errors through the anchor when there is none.
    let caller_base = crate::module_builder::default_lean_path_anchor_cwd().ok().flatten();
    for p in caller_dirs {
        let anchored =
            crate::module_builder::anchor_lean_path_entry_with_base(p, caller_base.as_deref())?;
        push_unique(&mut merged, crate::module_builder::path_to_utf8_lean_path_entry(&anchored)?);
    }
    for s in tc_tail {
        push_unique(&mut merged, s);
    }
    // The one map write, last: every fallible step has run, so an error leaves the map
    // untouched (a serve completes whole or not at all).
    env_map.insert("LEAN_PATH".to_string(), merged.join(":"));
    Ok(())
}

pub(super) fn hardlink_tree_recursive(src: &Path, dst: &Path) -> usize {
    let Ok(entries) = fs::read_dir(src) else {
        return 0;
    };
    let _ = fs::create_dir_all(dst);
    let mut count = 0usize;
    for entry in entries.flatten() {
        let path = entry.path();
        let name = entry.file_name();
        if name == ".git" {
            continue;
        }
        let target = dst.join(&name);
        if path.is_dir() {
            count += hardlink_tree_recursive(&path, &target);
        } else if path.is_file()
            && !target.exists()
            && (fs::hard_link(&path, &target).is_ok() || fs::copy(&path, &target).is_ok())
        {
            count += 1;
        }
    }
    count
}

pub(super) fn strip_module_artifact_rel_slash(rel_path: &Path) -> Option<String> {
    let rel_str = rel_path.to_string_lossy().replace('\\', "/");
    let stripped = rel_str
        .strip_prefix("lib/lean/")
        .or_else(|| rel_str.strip_prefix("ir/"))?;
    let stripped = stripped.strip_suffix(".hash").unwrap_or(stripped);
    for suffix in [
        ".olean.server",
        ".olean.private",
        ".ir.sig",
        ".olean",
        ".ilean",
        ".ir",
        ".trace",
        ".setup.json",
        ".c",
    ] {
        if let Some(stem) = stripped.strip_suffix(suffix) {
            if !stem.is_empty() {
                return Some(stem.to_string());
            }
        }
    }
    None
}

pub(super) fn is_worktree_module_identical_to_main(
    main_project_dir: &Path,
    wt_project_dir: &Path,
    rel_slash: &str,
    memo: &mut HashMap<String, bool>,
    visiting: &mut HashSet<String>,
) -> bool {
    if let Some(&res) = memo.get(rel_slash) {
        return res;
    }
    if !visiting.insert(rel_slash.to_string()) {
        return true;
    }
    let main_src = resolve_project_lean_source(main_project_dir, rel_slash);
    let wt_src = resolve_project_lean_source(wt_project_dir, rel_slash);
    let ok = match (main_src, wt_src) {
        (None, None) => true,
        (Some(ms), Some(ws)) => {
            let same_hash = match (
                compute_cached_source_blake3(&ms),
                compute_cached_source_blake3(&ws),
            ) {
                (Some(mh), Some(wh)) => mh == wh,
                _ => false,
            };
            let main_olean = main_project_dir
                .join(".lake/build/lib/lean")
                .join(format!("{}.olean", rel_slash));
            let main_olean_fresh = match (
                fs::metadata(&main_olean).and_then(|m| m.modified()),
                fs::metadata(&ms).and_then(|m| m.modified()),
            ) {
                (Ok(om), Ok(sm)) => om >= sm,
                _ => false,
            };
            if !same_hash || !main_olean_fresh {
                false
            } else if let Some(imps) = read_header_imports_from_file(&ws) {
                imps.into_iter().all(|imp| {
                    let imp_slash = crate::module_builder::module_name_to_rel_slash(&imp);
                    if resolve_project_lean_source(main_project_dir, &imp_slash).is_some()
                        || resolve_project_lean_source(wt_project_dir, &imp_slash).is_some()
                    {
                        is_worktree_module_identical_to_main(
                            main_project_dir,
                            wt_project_dir,
                            &imp_slash,
                            memo,
                            visiting,
                        )
                    } else {
                        true
                    }
                })
            } else {
                false
            }
        }
        _ => false,
    };
    visiting.remove(rel_slash);
    memo.insert(rel_slash.to_string(), ok);
    ok
}

pub(super) fn hardlink_worktree_build_tree_verified(
    main_project_dir: &Path,
    wt_project_dir: &Path,
    build_root: &Path,
    src: &Path,
    dst: &Path,
    memo: &mut HashMap<String, bool>,
) -> usize {
    let Ok(entries) = fs::read_dir(src) else {
        return 0;
    };
    let _ = fs::create_dir_all(dst);
    let mut count = 0usize;
    for entry in entries.flatten() {
        let path = entry.path();
        let name = entry.file_name();
        let name_str = name.to_string_lossy();
        if name_str == ".git"
            || name_str == ".turbo_verified_sources.json"
            || name_str == ".turbo_lean_verified_sources.json"
        {
            continue;
        }
        let target = dst.join(&name);
        if path.is_dir() {
            count += hardlink_worktree_build_tree_verified(
                main_project_dir,
                wt_project_dir,
                build_root,
                &path,
                &target,
                memo,
            );
        } else if path.is_file() && !target.exists() {
            if let Ok(rel_in_build) = path.strip_prefix(build_root) {
                if let Some(rel_slash) = strip_module_artifact_rel_slash(rel_in_build) {
                    let mut visiting = HashSet::new();
                    if !is_worktree_module_identical_to_main(
                        main_project_dir,
                        wt_project_dir,
                        &rel_slash,
                        memo,
                        &mut visiting,
                    ) {
                        continue;
                    }
                }
            }
            if fs::copy(&path, &target).is_ok() {
                #[cfg(unix)]
                {
                    use std::os::unix::fs::PermissionsExt;
                    let _ = fs::set_permissions(&target, fs::Permissions::from_mode(0o644));
                }
                count += 1;
            }
        }
    }
    count
}

#[allow(clippy::type_complexity)]
pub(super) static WORKTREE_AUTO_LINK_DISABLED_MEMO: std::sync::OnceLock<
    std::sync::Mutex<
        HashMap<
            PathBuf,
            (
                u64,
                Option<(PathBuf, crate::module_builder::FileStatFingerprint)>,
                bool,
            ),
        >,
    >,
> = std::sync::OnceLock::new();

pub(crate) fn clear_worktree_auto_link_memo() {
    if let Some(m) = WORKTREE_AUTO_LINK_DISABLED_MEMO.get() {
        if let Ok(mut g) = m.lock() {
            g.clear();
        }
    }
}

/// True when auto worktree `.lake` linking is opted out. Any one of `--no-auto-worktree-link`
/// (which sets `TURBO_LEAN_NO_WORKTREE_LINK`), `TURBO_LEAN_NO_WORKTREE_LINK=1`, or
/// `[worktree] auto_link = false` in `turbo-lean.toml` is enough.
pub(crate) fn worktree_auto_link_disabled(project_dir: &Path) -> bool {
    if crate::shm_cache::parse_relaxed_bool(
        &std::env::var("TURBO_LEAN_NO_WORKTREE_LINK").unwrap_or_default(),
    ) == Some(true)
    {
        return true;
    }
    let window = crate::module_builder::current_memo_window();
    let memo =
        WORKTREE_AUTO_LINK_DISABLED_MEMO.get_or_init(|| std::sync::Mutex::new(HashMap::new()));
    let toml_path = crate::shm_cache::find_nearest_project_toml(Some(project_dir));
    let toml_stat = toml_path.as_deref().map(|tp| {
        (
            tp.to_path_buf(),
            crate::module_builder::path_stat_fingerprint(tp),
        )
    });
    if let Ok(g) = memo.lock() {
        if let Some((w, cached_toml, res)) = g.get(project_dir) {
            if *w == window && *cached_toml == toml_stat {
                return *res;
            }
        }
    }
    let computed: Option<bool> = match toml_path.as_deref() {
        None => Some(false),
        Some(p) => fs::read_to_string(p).ok().map(|t| {
            crate::shm_cache::toml_value(&t, "worktree", "auto_link")
                .and_then(|v| crate::shm_cache::parse_relaxed_bool(&v))
                == Some(false)
        }),
    };
    let res = match computed {
        Some(v) => v,
        None => return true,
    };
    if let Ok(mut g) = memo.lock() {
        if crate::module_builder::current_memo_window() == window {
            if g.len() >= 1024 {
                g.clear();
            }
            g.insert(project_dir.to_path_buf(), (window, toml_stat, res));
        }
    }
    res
}

/// Automatically detect if `project_dir` is inside a git worktree (`git worktree add`) whose `.lake/build/lib`
/// is missing, and hardlink verified `.lake/build` + `.lake/packages` from the main repository's `.lake/` in `< 5 ms`.
pub(crate) fn auto_hardlink_worktree_oleans_from_main_repo(project_dir: &Path) -> usize {
    if worktree_auto_link_disabled(project_dir) {
        return 0;
    }
    if project_dir.join(".lake/build/lib").is_dir() {
        return 0;
    }
    let mut cur = Some(project_dir);
    let mut found_wt_root: Option<PathBuf> = None;
    while let Some(dir) = cur {
        if dir.join(".git").is_file() {
            found_wt_root = Some(dir.to_path_buf());
            break;
        }
        cur = dir.parent();
    }
    let Some(wt_root) = found_wt_root else {
        return 0;
    };
    let Ok(git_file) = fs::read_to_string(wt_root.join(".git")) else {
        return 0;
    };
    let Some(gitdir_str) = git_file
        .lines()
        .find_map(|l| l.strip_prefix("gitdir:").map(str::trim))
    else {
        return 0;
    };
    let gitdir_path = if Path::new(gitdir_str).is_absolute() {
        PathBuf::from(gitdir_str)
    } else {
        wt_root.join(gitdir_str)
    };
    let main_git_dir = if let Ok(common) = fs::read_to_string(gitdir_path.join("commondir")) {
        gitdir_path.join(common.trim())
    } else if let Some(p) = gitdir_path.parent().and_then(|p| p.parent()) {
        p.to_path_buf()
    } else {
        return 0;
    };
    let Ok(canon_git) = main_git_dir.canonicalize() else {
        return 0;
    };
    let Some(main_repo_root) = canon_git.parent() else {
        return 0;
    };
    let rel_sub = project_dir.strip_prefix(&wt_root).unwrap_or(Path::new(""));
    let main_project_dir = main_repo_root.join(rel_sub);
    if !main_project_dir.join(".lake").is_dir() {
        return 0;
    }
    for cfg_name in ["lean-toolchain", "lake-manifest.json"] {
        let m_cfg = main_project_dir.join(cfg_name);
        let w_cfg = project_dir.join(cfg_name);
        match (m_cfg.is_file(), w_cfg.is_file()) {
            (true, true) => {
                if fs::read(&m_cfg).ok() != fs::read(&w_cfg).ok() {
                    return 0;
                }
            }
            (false, false) => {}
            _ => return 0,
        }
    }
    let (Ok(m_cands), Ok(w_cands)) = (
        crate::module_builder::workspace_lake_config_candidates(&main_project_dir),
        crate::module_builder::workspace_lake_config_candidates(project_dir),
    ) else {
        return 0;
    };
    let rel_cands = |base: &Path, cands: &[PathBuf]| -> Option<Vec<(PathBuf, Vec<u8>)>> {
        let canon_base = base.canonicalize().unwrap_or_else(|_| base.to_path_buf());
        let mut out = Vec::with_capacity(cands.len());
        for c in cands {
            let canon_c = c.canonicalize().ok()?;
            let rel = canon_c.strip_prefix(&canon_base).ok()?.to_path_buf();
            let bytes = fs::read(&canon_c).ok()?;
            out.push((rel, bytes));
        }
        out.sort_by(|a, b| a.0.cmp(&b.0));
        Some(out)
    };
    match (
        rel_cands(&main_project_dir, &m_cands),
        rel_cands(project_dir, &w_cands),
    ) {
        (Some(mc), Some(wc)) if mc == wc => {}
        _ => return 0,
    }
    let may_have_inputs =
        crate::module_builder::workspace_may_declare_lake_inputs(&main_project_dir)
            || crate::module_builder::workspace_may_declare_lake_inputs(project_dir);
    let mut main_inputs_verified = true;
    if may_have_inputs {
        let (Ok(m_cfg), Ok(w_cfg)) = (
            crate::module_builder::resolve_project_config(&main_project_dir),
            crate::module_builder::resolve_project_config(project_dir),
        ) else {
            return 0;
        };
        let (Ok(m_dig), Ok(w_dig)) = (
            crate::module_builder::workspace_lake_inputs_digest(&m_cfg),
            crate::module_builder::workspace_lake_inputs_digest(&w_cfg),
        ) else {
            return 0;
        };
        if m_dig != w_dig || m_cfg.canonical_config_digest != w_cfg.canonical_config_digest {
            return 0;
        }
        if !m_dig.is_empty() {
            // Only link `.olean` artifacts from `main_project_dir` when its verified manifest
            // proves those `.olean`s were built against `m_dig` (preventing stale `.olean`s from
            // an un-rebuilt dirty main repo from being copied into a worktree with matching bytes).
            main_inputs_verified = load_verified_project_manifest(&main_project_dir).is_some()
                && m_cfg.dep_pkgs.iter().all(|dp| {
                    let dp_build = dp.build_root();
                    if !dp_build.is_dir() {
                        return true;
                    }
                    fs::read(dp_build.join(".turbo_verified_sources.json"))
                        .ok()
                        .and_then(|b| {
                            serde_json::from_slice::<crate::module_builder::VerifiedDepManifest>(&b)
                                .ok()
                        })
                        .is_some_and(|m| m.lake_inputs_digest == m_dig)
                });
            if !main_inputs_verified {
                return 0;
            }
        }
    }
    let _ = main_inputs_verified;
    let mut linked = 0usize;
    let src_pkgs = main_project_dir.join(".lake").join("packages");
    if src_pkgs.is_dir() {
        linked += hardlink_tree_recursive(&src_pkgs, &project_dir.join(".lake").join("packages"));
    }
    let src_build = main_project_dir.join(".lake").join("build");
    if src_build.is_dir() {
        let mut memo = HashMap::new();
        linked += hardlink_worktree_build_tree_verified(
            &main_project_dir,
            project_dir,
            &src_build,
            &src_build,
            &project_dir.join(".lake").join("build"),
            &mut memo,
        );
    }
    linked
}

/// Validate a served Lake env's own `LEAN_PATH` entries and return them with the path each
/// names. Both cached tiers (the SQLite row and the shared-memory copy, through
/// `validated_lake_env`) run this before they serve, since an entry can stop being usable
/// after it was cached. A fresh spawn (the resolvers' floor tier and
/// `spawn_and_serve_lake_env`) serves the pairs its own construction validated instead.
/// Every entry must be absolute, so the raw string names the dir that was checked.
/// A built entry is one `canonicalize`; an unbuilt leaf goes through
/// `path_to_utf8_lean_path_entry`, so a dangling chain to a non-UTF-8 target fails too.
pub(crate) fn validate_project_lean_path_entries(
    env_map: &HashMap<String, String>,
) -> Result<Vec<(PathBuf, String)>> {
    let Some(entry) = env_map.get("LEAN_PATH") else {
        return Ok(Vec::new());
    };
    let mut pairs = Vec::new();
    for p in crate::module_builder::split_lean_path_entries(std::ffi::OsStr::new(entry)) {
        let entry_label = p.display().to_string();
        let pair = (|| -> Result<(PathBuf, String)> {
            anyhow::ensure!(
                p.to_str().is_some_and(|s| !s.contains('\0')),
                "non-UTF8 LEAN_PATH is unsupported"
            );
            anyhow::ensure!(p.is_absolute(), "Lake env LEAN_PATH entry must be absolute");
            // One rule for hits and misses: a built entry canonicalizes, and an unbuilt leaf
            // takes the spawn's check, which chases every symlink hop (a valid-UTF-8 link can
            // point through further hops into a non-UTF-8 dir).
            match fs::canonicalize(&p) {
                Ok(canon) => {
                    anyhow::ensure!(
                        canon.to_str().is_some_and(|s| !s.contains('\0')),
                        "non-UTF8 LEAN_PATH is unsupported"
                    );
                }
                Err(_) => {
                    crate::module_builder::path_to_utf8_lean_path_entry(&p)?;
                }
            }
            let s = p
                .to_str()
                .map(str::to_owned)
                .ok_or_else(|| anyhow::anyhow!("non-UTF8 LEAN_PATH is unsupported"))?;
            Ok((p, s))
        })()
        .with_context(|| {
            format!("project Lake env LEAN_PATH entry `{entry_label}` is not usable")
        })?;
        pairs.push(pair);
    }
    Ok(pairs)
}

/// Append the serving request's filtered inherited `LD_LIBRARY_PATH` to the env's
/// tool-derived one, at serve time only: the map is cached per project, the inherited
/// value is per request. Which value is read, and its drop warning, is
/// `inherited_ld_library_path`'s one decision, shared with the module-compile builder.
fn append_inherited_ld_library_path(env_map: &mut HashMap<String, String>) {
    let Some(orig) = crate::module_builder::inherited_ld_library_path() else {
        return;
    };
    let inherited =
        crate::module_builder::split_inherited_utf8_env_entries(&orig, SearchPathVar::LdLibraryPath);
    if inherited.is_empty() {
        return;
    }
    let entry = env_map.entry("LD_LIBRARY_PATH".to_string()).or_default();
    let mut parts: Vec<String> = entry
        .split(':')
        .filter(|s| !s.is_empty())
        .map(str::to_owned)
        .collect();
    for s in inherited {
        if !parts.contains(&s) {
            parts.push(s);
        }
    }
    *entry = parts.join(":");
}

/// A Lake env whose `pairs` were produced by validating its own `map`, the tie the serve
/// half depends on. Only the two validation producers construct one
/// (`validated_lake_env`, `SpawnedLakeEnv::into_validated`) and the fields are private,
/// so a serve of an unvalidated or mismatched pair does not compile.
pub(crate) struct ValidatedLakeEnv {
    map: HashMap<String, String>,
    pairs: Vec<(PathBuf, String)>,
}

impl ValidatedLakeEnv {
    /// Toolchain sanitize between validation and serve — the one mutation the resolver
    /// pipeline admits there. It edits no `LEAN_PATH` entry, so the pairs stay tied.
    fn sanitize_toolchain(&mut self, canon_dir: &Path) -> Result<()> {
        sanitize_toolchain_env(canon_dir, &mut self.map)
    }

    /// The one serve half, consuming the proof: merge the caller's `LEAN_PATH`, append the
    /// inherited `LD_LIBRARY_PATH`, and apply `LEAN_STACK_SIZE_KB`. Every server runs this
    /// body, so no two serves can drift. Consuming `self` means a caller gets a fully
    /// served map or an error, never a half-mutated one.
    pub(crate) fn into_served(mut self, caller_lp: Option<&str>) -> Result<HashMap<String, String>> {
        serve_env_in_place(&mut self.map, &self.pairs, caller_lp)?;
        Ok(self.map)
    }
}

/// The serve body `into_served` runs; tests drive it through the shim below, since a
/// consuming serve leaves no map to inspect after a failure.
fn serve_env_in_place(
    env_map: &mut HashMap<String, String>,
    pairs: &[(PathBuf, String)],
    caller_lp: Option<&str>,
) -> Result<()> {
    merge_caller_lean_path_entries(env_map, pairs, caller_lp)?;
    append_inherited_ld_library_path(env_map);
    apply_lean_stack_size(env_map);
    Ok(())
}

/// Test-only drive of the serve body over an untied `(map, pairs)` pair, for hand-built
/// inputs the production constructors never produce (a keyless map, empty pairs, a bad
/// caller value).
#[cfg(test)]
pub(crate) fn finish_serve_untied(
    env_map: &mut HashMap<String, String>,
    pairs: &[(PathBuf, String)],
    caller_lp: Option<&str>,
) -> Result<()> {
    serve_env_in_place(env_map, pairs, caller_lp)
}

/// `LEAN_STACK_SIZE_KB` is a per-process override, so it is applied at serve time and never
/// cached; the unconditional insert also overrides any stale row value. Whose value is
/// `resolved_lean_stack_size_kb`'s one decision.
fn apply_lean_stack_size(env_map: &mut HashMap<String, String>) {
    env_map.insert(
        "LEAN_STACK_SIZE_KB".to_string(),
        crate::module_builder::resolved_lean_stack_size_kb(),
    );
}

/// A raw `lake_env_cache` row in its cache form (`spawn_lake_env_with_pairs`). The map is
/// private to this module, so a row becomes a process env only through the resolver's
/// validate-sanitize-serve pipeline; the accessors hand out single facts, never the map.
pub(crate) struct CachedLakeEnvRow {
    map: HashMap<String, String>,
    /// The row's `env_json` column byte for byte, so a heal deletes exactly the row it
    /// read (`delete_lake_env`'s compare-and-delete) and never a fresh row a concurrent
    /// writer upserted under the same key.
    raw_json: String,
}

impl CachedLakeEnvRow {
    /// Wrap a deserialized row (`get_lake_env`'s read). `pub(crate)` only for db.rs;
    /// constructing one grants nothing, since the map stays private.
    pub(crate) fn from_cache(map: HashMap<String, String>, raw_json: String) -> Self {
        Self { map, raw_json }
    }
    /// The row's own `LEAN_PATH` string, for a remote lean path from a warm cache without a
    /// spawn, and only from a row that passes `check_cache_form`, so no relative cached
    /// entry reaches the remote builder. A failing row reads as no cache.
    pub(crate) fn cache_form_lean_path(&self) -> Option<&str> {
        check_cache_form(&self.map).ok()?;
        self.map.get("LEAN_PATH").map(String::as_str)
    }
    /// Test-only view of the raw map, for asserting what the cache holds.
    #[cfg(test)]
    pub(crate) fn cache_form_map(&self) -> &HashMap<String, String> {
        &self.map
    }
}

/// What a `lake_env_cache` read found (`TurboStore::get_lake_env`). The read is pure: it
/// names an unreadable row and leaves it, and the resolvers decide what that costs
/// (`read_lake_env_row`), so the one heal lives beside the resolver's other heal instead of
/// inside a getter.
pub(crate) enum LakeEnvRowRead {
    Miss,
    Hit(CachedLakeEnvRow),
    /// The row exists but cannot be read (NULL, not UTF-8, unparsable JSON). `raw` is the
    /// exact bytes read (None for the schema-impossible NULL), so the heal's byte-compare
    /// delete names exactly the row that was read; `cause` says why it is unreadable.
    Unreadable { raw: Option<Vec<u8>>, cause: String },
}

impl LakeEnvRowRead {
    /// Test-only: the row a read found, when it found a readable one.
    #[cfg(test)]
    pub(crate) fn into_hit(self) -> Option<CachedLakeEnvRow> {
        match self {
            Self::Hit(row) => Some(row),
            Self::Miss | Self::Unreadable { .. } => None,
        }
    }
    /// Test-only: true when no row exists under the key at all.
    #[cfg(test)]
    pub(crate) fn is_miss(&self) -> bool {
        matches!(self, Self::Miss)
    }
}

/// The resolvers' row read: an unreadable row is healed (`heal_lake_env_row`) and reads as
/// a miss, so the resolve falls through to a fresh spawn and only a real SQLite failure
/// propagates. Both store-backed readers (the resolver tiers and the remote-path read) go
/// through it, so they share one error policy.
pub(crate) fn read_lake_env_row(
    store: &TurboStore,
    key: &LakeEnvKey,
    dir: &ProjectDir,
) -> Result<Option<CachedLakeEnvRow>> {
    Ok(match store.get_lake_env(key.as_str())? {
        LakeEnvRowRead::Miss => None,
        LakeEnvRowRead::Hit(row) => Some(row),
        LakeEnvRowRead::Unreadable { raw, cause } => {
            heal_lake_env_row(store, key, dir, "an unreadable", raw.as_deref(), &cause);
            None
        }
    })
}

/// The text every Lake-env discard warning starts with, whichever tier discards (an
/// unreadable or invalid SQLite row, an invalid shared-memory copy), so one match finds a
/// heal of any kind. It ends before the article: each site's adjective carries its own
/// (`an invalid`), so a tier whose adjective takes `a` prints it right.
const LAKE_ENV_DISCARD_WARNING: &str = "[turbo-lean] warning: discarding";

/// The resolvers' ONE warn-and-delete for a row they will not serve: an unreadable one
/// (`read_lake_env_row`) or a readable one that fails validation (the SQLite tier), with
/// `adjective` naming which, article included (`an unreadable`). It compares and deletes exactly the BYTES that were read, so a
/// concurrent writer's fresh row is never taken, and names the cause (`dir` names the
/// project, where the hashed key would tell a reader nothing). A row with no bytes to
/// compare (`raw: None`, the schema-impossible NULL) is warned and served as a miss but
/// LEFT IN PLACE: byte-compare-or-miss is the whole delete rule, and a second delete shape
/// would be a second rule to keep precise. A delete failure is a note, never an error: the
/// caller serves the miss either way.
fn heal_lake_env_row(
    store: &TurboStore,
    key: &LakeEnvKey,
    dir: &ProjectDir,
    adjective: &str,
    raw: Option<&[u8]>,
    cause: &str,
) {
    let drop_note = match raw {
        Some(bytes) => match store.delete_lake_env(key.as_str(), bytes) {
            Ok(()) => String::new(),
            Err(del) => {
                format!("; the row could not be deleted and will be re-read: {del:#}")
            }
        },
        None => "; the row holds no bytes to compare, so it is left in place and will \
                 be re-read as a miss"
            .to_string(),
    };
    eprintln!(
        "{LAKE_ENV_DISCARD_WARNING} {adjective} cached Lake env for `{}`: {cause}{drop_note}",
        dir.display()
    );
}

/// The exact key set `spawn_lake_env_with_pairs` produces: the three search-path variables
/// plus `ToolchainExecutables::apply_env`'s tool pins. A row carrying any other key heals
/// like a keyless one, since the serve-side sanitize/apply overwrite only their own keys
/// and a foreign key (an injected `LD_PRELOAD`) would ride the served env. This is the
/// belt behind the verified-private staging namespace. A key `apply_env` gains that this
/// list lacks turns every fresh resolve into a hard cache-form error.
const CACHE_FORM_KEYS: [&str; 7] = [
    "LEAN_PATH",
    "LEAN_SRC_PATH",
    "LD_LIBRARY_PATH",
    "PATH",
    "LEAN",
    "LAKE",
    "LEANC",
];

/// The cache-form string rule, in one place: only `CACHE_FORM_KEYS`, the three path-list
/// variables present, `LEAN_PATH` and `LEAN_SRC_PATH` non-empty, every entry absolute and
/// NUL-free. Presence mirrors the spawn, which inserts all three unconditionally, so a
/// foreign or truncated row heals instead of serving as a hit. The fresh spawn, the shm
/// promote and the SQLite hit all run it, so the cache form's guarantee comes from this
/// check, not from how a map was built.
fn check_cache_form(map: &HashMap<String, String>) -> Result<()> {
    for k in map.keys() {
        if !CACHE_FORM_KEYS.contains(&k.as_str()) {
            anyhow::bail!("cached Lake env carries `{k}`, which no spawn of this cache form produces");
        }
    }
    for var in SearchPathVar::ALL {
        let name = var.as_str();
        let v = map.get(name).with_context(|| {
            format!("Lake env cache form is missing `{name}`, which every spawn inserts")
        })?;
        if v.is_empty() {
            // Only `LD_LIBRARY_PATH` may spawn empty (`may_be_empty_in_cache_form`).
            if var.may_be_empty_in_cache_form() {
                continue;
            }
            anyhow::bail!("cached Lake env `{name}` is empty, which no spawn of this variable produces");
        }
        // Split the way the variable's CONSUMER does (`SearchPathVar::separators`) and hold
        // every element to the lake-entry rule, EMPTIES INCLUDED: the spawn joins validated
        // non-empty entries, so an empty element in a row is corruption — and Lean's own
        // search-path parse keeps one, turning a module lookup through it into a relative
        // path against the cwd (the loader reads an empty entry the same way).
        for e in v.split(var.separators()) {
            if let Some(err) = crate::module_builder::lake_env_entry_error(e, var) {
                anyhow::bail!("{}", err.describe(e, var));
            }
        }
    }
    Ok(())
}

/// A map proven to be in the cache form, the only thing `put_lake_env` accepts: its one
/// real constructor runs `check_cache_form` itself, in every build, so no caller can
/// persist a served or hand-built map (the write side of `CachedLakeEnvRow`'s contract).
pub(crate) struct CacheFormLakeEnv(HashMap<String, String>);

impl CacheFormLakeEnv {
    /// Checks `map` and wraps a copy of it: checking and minting are one step. The check
    /// is a pure pass over a small map, so a tier that already ran it (the shm promote,
    /// through `validated_lake_env`; the spawn, which checks every spawn whether it
    /// persists or not) pays a second cheap pass for the guarantee. The SQLite hit, which
    /// serves without persisting, mints nothing and copies nothing.
    fn check(map: &HashMap<String, String>) -> Result<Self> {
        check_cache_form(map)?;
        Ok(Self(map.clone()))
    }
    /// Test-only: wrap an arbitrary map, for planting deliberately bad rows.
    #[cfg(test)]
    pub(crate) fn from_raw_for_tests(map: HashMap<String, String>) -> Self {
        Self(map)
    }
    /// The map, for the store to serialize. Reading is not the hazard; constructing is.
    pub(crate) fn as_map(&self) -> &HashMap<String, String> {
        &self.0
    }
}

/// The staging filename of a project's shared Lake-env copy, the one place the format
/// lives (tests use it too).
pub(crate) fn lake_env_shm_path(store: &TurboStore, key: &LakeEnvKey) -> PathBuf {
    store.fast_staging_dir().join(format!(
        "lake_env_v2_{}_{}.json",
        crate::build_epoch_short(),
        key.as_str()
    ))
}

/// One validated read for both cached tiers, and their `ValidatedLakeEnv` producer: the
/// cheap string rule first (`check_cache_form`), then the canonicalizing `LEAN_PATH` walk,
/// whose pairs come back tied to the map. Both tiers accept or discard on the same checks,
/// and nothing is copied here: only the shm tier, which persists what it serves, takes a
/// cache-form copy of its own.
fn validated_lake_env(map: HashMap<String, String>) -> Result<ValidatedLakeEnv> {
    check_cache_form(&map)?;
    let pairs = validate_project_lean_path_entries(&map)?;
    Ok(ValidatedLakeEnv { map, pairs })
}

/// The three-tier resolve both public resolvers share: the SQLite `lake_env_cache` row, the
/// shared-memory copy, then a fresh spawn. Every tier validates before it serves, nothing
/// persists unvalidated, and an invalid row or shm file is discarded with a warning so the
/// resolve falls through to the spawn, whose own validation is the floor. The returned map
/// is served; what persists is always the raw cache form. The bool is "the SQLite tier
/// answered", `resolve_lake_env`'s public hit flag. The row key is cut HERE, from the dir
/// it resolves (`LakeEnvKey::for_dir`), so the two wrappers share every step after their
/// caller read and neither can hand the tiers a key for another dir.
fn resolve_env_tiers(
    store: &TurboStore,
    canon_dir: &ProjectDir,
    // Read once by the wrapper before any side effect, so a bad caller LEAN_PATH refuses
    // before anything is mutated.
    caller_lp: Option<&str>,
) -> Result<(HashMap<String, String>, bool)> {
    let key = &LakeEnvKey::for_dir(canon_dir);
    let shm_env_path = lake_env_shm_path(store, key);

    if let Some(row) = read_lake_env_row(store, key, canon_dir)? {
        let CachedLakeEnvRow {
            map: cached,
            raw_json,
        } = row;
        match validated_lake_env(cached) {
            Ok(mut venv) => {
                venv.sanitize_toolchain(canon_dir)?;
                return Ok((venv.into_served(caller_lp)?, true));
            }
            Err(e) => {
                // Self-healing: a row that stopped validating is discarded and the resolve
                // falls through.
                heal_lake_env_row(
                    store,
                    key,
                    canon_dir,
                    "an invalid",
                    Some(raw_json.as_bytes()),
                    &format!("{e:#}"),
                );
            }
        }
    }

    if let Some(bytes) = crate::shm_cache::read_staging_nofollow(&shm_env_path) {
        if let Ok(env_map) = serde_json::from_slice::<HashMap<String, String>>(&bytes) {
            if !env_map.is_empty() {
                // Validated before the SQLite copy, so a bad shm file never becomes a row.
                // The nofollow staging read never follows a symlink planted at the shm name.
                // The copy is inherent here: it persists while the map serves, and minting it
                // runs the cache-form check again (`CacheFormLakeEnv::check`).
                let promoted = validated_lake_env(env_map).and_then(|venv| {
                    let cache_copy = CacheFormLakeEnv::check(&venv.map)?;
                    Ok((venv, cache_copy))
                });
                match promoted {
                    Ok((mut venv, cache_copy)) => {
                        let _ = store.put_lake_env(key.as_str(), &cache_copy);
                        venv.sanitize_toolchain(canon_dir)?;
                        return Ok((venv.into_served(caller_lp)?, false));
                    }
                    Err(e) => {
                        eprintln!(
                            "{LAKE_ENV_DISCARD_WARNING} an invalid shared-memory Lake env for `{}`: {e:#}",
                            canon_dir.display()
                        );
                        // Accepts the lost-fresh-copy race on purpose: a file has no atomic
                        // compare-and-unlink, losing a concurrent fresh copy costs one spawn,
                        // and the durable tier's delete carries the real compare.
                        let _ = fs::remove_file(&shm_env_path);
                    }
                }
            }
        }
    }

    // A spawn failure is final: it is the floor the healing above falls back to. The
    // cache-form re-check runs on EVERY spawn, persisted or not, so a spawn that breaks the
    // form fails outright instead of serving; it also gates both persists, so nothing
    // reaches either store unvalidated.
    let spawned = spawn_lake_env_with_pairs(canon_dir)?;
    // The rule's wording speaks of a cached env; this map was just spawned, so the context
    // says whose check failed.
    check_cache_form(&spawned.map).context("a fresh Lake env spawn failed its own cache-form check")?;
    // Served but never persisted when uncacheable (`SpawnedLakeEnv::cacheable`), so only a
    // cacheable spawn pays for the copy it persists, whose mint checks the map again.
    if spawned.cacheable {
        let cache_copy = CacheFormLakeEnv::check(&spawned.map)?;
        if let Ok(bytes) = serde_json::to_vec(cache_copy.as_map()) {
            let _ = crate::shm_cache::atomic_write_shm(&shm_env_path, &bytes);
        }
        let _ = store.put_lake_env(key.as_str(), &cache_copy);
    }
    let mut venv = spawned.into_validated();
    venv.sanitize_toolchain(canon_dir)?;
    Ok((venv.into_served(caller_lp)?, false))
}

/// Resolve `LEAN_PATH` and environment variables once via the SQLite `lake_env_cache` row,
/// the staging dir's shared copy, or a fresh spawn (`resolve_env_tiers`; a hit costs the
/// row read plus its revalidation).
pub(crate) fn resolve_lake_env(
    store: &TurboStore,
    project_dir: &Path,
) -> Result<(HashMap<String, String>, bool)> {
    // The caller read comes first: the hardlink below mutates the worktree, so the one
    // refusal that depends on nothing on disk runs before it.
    let caller_lp = crate::module_builder::caller_lean_path_utf8()?;
    // The mint: the key and every tier read this one spelling (`ProjectDir`).
    let canon_dir = absolute_project_dir(project_dir)?;
    let _ = auto_hardlink_worktree_oleans_from_main_repo(&canon_dir);
    resolve_env_tiers(store, &canon_dir, caller_lp.as_deref())
}

/// The resolve for a caller that already holds a minted dir (the post-build warm). It answers
/// the map alone: the tiers' hit flag has no reader on this path. Both resolvers are thin
/// wrappers over `resolve_env_tiers`, which owns the key cut and every tier, so the two can
/// differ only in what runs BEFORE the tiers. `resolve_lake_env` does not call this one,
/// because its caller read must come before its hardlink and this function reads the caller's
/// value itself: a call through here would read it a second time, after the worktree mutation.
pub(crate) fn resolve_lake_env_for_dir(
    store: &TurboStore,
    canon_dir: &ProjectDir,
) -> Result<HashMap<String, String>> {
    let caller_lp = crate::module_builder::caller_lean_path_utf8()?;
    Ok(resolve_env_tiers(store, canon_dir, caller_lp.as_deref())?.0)
}

/// Ignore executable/PATH values from cached or project-provided Lake environments.
pub(crate) fn resolve_lean_bin(project: &Path) -> Result<String> {
    Ok(
        crate::module_builder::ToolchainExecutables::resolve(project, &detect_toolchain(project))?
            .lean
            .to_string_lossy()
            .into_owned(),
    )
}

pub(super) fn sanitize_toolchain_env(project: &Path, env: &mut HashMap<String, String>) -> Result<()> {
    crate::module_builder::ToolchainExecutables::resolve(project, &detect_toolchain(project))?
        .apply_env(env);
    Ok(())
}

/// The project's lean-lib dirs with their `LEAN_PATH` entry strings, validated once as each
/// dir is collected so no consumer re-walks them. A declared dir (the project's own and
/// manifest packages) that exists fails hard when the lake-entry rule rejects its entry;
/// an absent one whose entry fails the rule is skipped with a warning and marks the spawn
/// uncacheable (`SpawnedLakeEnv::cacheable`); an absent one that converts is kept. A
/// scan-only stray is skipped with a warning.
pub(crate) fn collect_project_lean_lib_dirs(
    project_dir: &ProjectDir,
) -> Result<Vec<(PathBuf, String)>> {
    Ok(collect_project_lean_lib_dirs_with_skips(project_dir)?.dirs)
}

/// What the lean-lib collector found, by name, so the skip flag cannot be confused with
/// any other bool at a call site.
pub(crate) struct CollectedLeanLibDirs {
    /// Each collected dir with its validated `LEAN_PATH` entry.
    pub(crate) dirs: Vec<(PathBuf, String)>,
    /// True when a declared dir was skipped; the spawn's `cacheable` flag is its negation.
    pub(crate) skipped_declared: bool,
}

/// `collect_project_lean_lib_dirs` plus whether any declared dir was skipped: the spawn's
/// `cacheable` flag reads it, while the remote path and the hash resolver filter on
/// existence themselves.
pub(crate) fn collect_project_lean_lib_dirs_with_skips(
    project_dir: &ProjectDir,
) -> Result<CollectedLeanLibDirs> {
    let mut skipped_declared = false;
    let mut dirs = Vec::new();
    let root_pkg = crate::module_builder::resolve_package_config(project_dir, false).ok();
    push_declared_lean(
        &mut dirs,
        root_pkg
            .as_ref()
            .map(|c| c.build_root().join(&c.lean_lib_dir))
            .unwrap_or_else(|| project_dir.join(".lake/build/lib/lean")),
        &mut skipped_declared,
    )?;
    push_declared_lean(
        &mut dirs,
        project_dir.join(".lake/build/lib/lean"),
        &mut skipped_declared,
    )?;
    if let Ok((_, manifest_pkgs, manifest_hash_opt)) =
        crate::module_builder::parse_lake_manifest(project_dir, false)
    {
        for mp in manifest_pkgs {
            let pkg_root = mp.dir.canonicalize().unwrap_or(mp.dir);
            push_declared_lean(
                &mut dirs,
                crate::module_builder::resolve_package_lean_lib_dir(
                    &pkg_root,
                    mp.config_file.as_deref(),
                ),
                &mut skipped_declared,
            )?;
        }
        if manifest_hash_opt.is_none() {
            let pkgs_rel = root_pkg
                .as_ref()
                .map(|c| c.packages_dir.as_path())
                .unwrap_or_else(|| Path::new(".lake/packages"));
            if let Ok(entries) = fs::read_dir(project_dir.join(pkgs_rel)) {
                let mut pkg_dirs: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
                pkg_dirs.sort();
                for pkg_dir in pkg_dirs {
                    let lib = crate::module_builder::resolve_package_lean_lib_dir(&pkg_dir, None);
                    if lib.is_dir() {
                        push_scanned_lean(&mut dirs, lib);
                    }
                }
            }
        }
    }
    if let Ok(entries) = fs::read_dir(project_dir.join(".lake/packages")) {
        let mut pkg_libs: Vec<PathBuf> = entries
            .flatten()
            .map(|e| crate::module_builder::resolve_package_lean_lib_dir(&e.path(), None))
            .filter(|p| p.is_dir())
            .collect();
        pkg_libs.sort();
        for p in pkg_libs {
            push_scanned_lean(&mut dirs, p);
        }
    }
    Ok(CollectedLeanLibDirs {
        dirs,
        skipped_declared,
    })
}

/// The lake-entry rule (`lake_env_entry_error`) as a `Result`, for sites that compose it
/// with the UTF-8 conversion: a rejected entry becomes an error in the rule's own wording,
/// and each site decides the disposition (fail hard, warn and skip).
fn checked_entry(s: String, var: SearchPathVar) -> Result<String> {
    match crate::module_builder::lake_env_entry_error(&s, var) {
        None => Ok(s),
        Some(e) => Err(anyhow::anyhow!("{}", e.describe(&s, var))),
    }
}

/// Push a declared dir's `LEAN_PATH` entry: an existing declared dir the rule rejects fails
/// the resolve with the cause (a `we:ird` package dir would otherwise split into fragments).
fn push_declared_lean(
    dirs: &mut Vec<(PathBuf, String)>,
    p: PathBuf,
    skipped_declared: &mut bool,
) -> Result<()> {
    if dirs.iter().any(|(d, _)| *d == p) {
        return Ok(());
    }
    // An absent declared dir whose name passes the rule is still pushed: the cache key does
    // not change when the project builds, so a fresh-clone row must already carry it
    // (existence-filtering consumers drop it themselves). Only an absent dir whose name
    // fails the rule is skipped, with a warning.
    let conv = crate::module_builder::path_to_utf8_lean_path_entry(&p)
        .and_then(|s| checked_entry(s, SearchPathVar::LeanPath));
    let s = match conv {
        Ok(s) => s,
        Err(e) if !p.is_dir() => {
            // Two routes reach this skip: a package name, and the root config's own
            // `buildDir`/`leanLibDir`. The project dir itself is checked up front
            // (`ensure_project_dir_representable`).
            warn_declared_absent_skip_once(&p, &e);
            // Keeps the warning's "fails hard once it exists" promise
            // (`SpawnedLakeEnv::cacheable`).
            *skipped_declared = true;
            return Ok(());
        }
        Err(e) => {
            return Err(e)
                .with_context(|| format!("`{}` cannot be a LEAN_PATH entry", p.display()))
        }
    };
    dirs.push((p, s));
    Ok(())
}

/// Push a declared (project, manifest or toolchain) `LD_LIBRARY_PATH` entry through the
/// best-effort arm (`checked_ld_dir_entry`): an entry the rule rejects, or one that cannot
/// become UTF-8, drops with a warning. The hard failure for an unrepresentable declared
/// package stays the LEAN_PATH side's; `;` is the live case (legal in a path, a separator
/// to ld.so).
fn push_declared_ld(ld_parts: &mut Vec<String>, dir: &Path) {
    if let Some(s) = crate::module_builder::checked_ld_dir_entry(dir, "a Lake env") {
        if !ld_parts.contains(&s) {
            ld_parts.push(s);
        }
    }
}

/// A scanned `.lake/packages` dir that was skipped, with the check's own error as the
/// cause. Once per path per process (the scan runs on every resolve), in its own latch.
/// The zygote pool's own scan of the same folder warns through here too, so one stray
/// prints one line whichever reader meets it first.
pub(crate) fn warn_scan_skip_once(lib: &Path, e: &anyhow::Error) {
    static WARNED: crate::module_builder::WarnOnce = crate::module_builder::WarnOnce::new();
    if WARNED.first_time(format!("{:?}", lib.as_os_str()), "scan-skip") {
        eprintln!(
            "[turbo-lean] warning: skipping an unusable dir under .lake/packages: `{}`: {e:#}",
            lib.display()
        );
    }
}

/// An absent declared dir whose name fails the entry rule: skipped with a warning, since it
/// serves no consumer until it exists; once built it takes `push_declared_lean`'s hard arm.
/// Once per path, in its own latch.
fn warn_declared_absent_skip_once(dir: &Path, e: &anyhow::Error) {
    static WARNED: crate::module_builder::WarnOnce = crate::module_builder::WarnOnce::new();
    if WARNED.first_time(format!("{:?}", dir.as_os_str()), "declared-absent-skip") {
        eprintln!(
            "[turbo-lean] warning: skipping a declared Lake dir that is absent and cannot be a LEAN_PATH entry: `{}`: {e:#} (it fails the resolve hard once it exists)",
            dir.display()
        );
    }
}

/// A dir found only by scanning `.lake/packages` is skipped with a warning when it fails the
/// scan's entry check (`scanned_lean_dir_entry`): a leftover folder is not necessarily a
/// dependency, so one stray must not break every resolve. The validated entry string is
/// kept with the dir.
fn push_scanned_lean(dirs: &mut Vec<(PathBuf, String)>, lib: PathBuf) {
    if dirs.iter().any(|(d, _)| *d == lib) {
        return;
    }
    match scanned_lean_dir_entry(&lib) {
        Ok(s) => dirs.push((lib, s)),
        Err(e) => warn_scan_skip_once(&lib, &e),
    }
}

/// The check a dir found only by scanning `.lake/packages` passes to be a LEAN_PATH entry,
/// on its SPELLED text: the ancestor-chasing UTF-8 conversion, then the lake-entry rule, so
/// a spelled `:` is refused even when a symlink target is clean (the anchor's stricter
/// reading). Every reader of that scan runs it first, the zygote pool's included, so a
/// folder that is a stray to one reader is a stray to all of them.
pub(crate) fn scanned_lean_dir_entry(lib: &Path) -> Result<String> {
    crate::module_builder::path_to_utf8_lean_path_entry(lib)
        .and_then(|s| checked_entry(s, SearchPathVar::LeanPath))
}

pub(crate) fn try_resolve_remote_lean_path(
    canon_dir: &Path,
    env_vars: Option<&HashMap<String, String>>,
) -> Result<String> {
    // The mint: the daemon-arm caller (`main.rs`'s eval dispatch) hands in a raw dir.
    try_resolve_remote_lean_path_impl(
        &absolute_project_dir(canon_dir)?,
        env_vars.and_then(|e| e.get("LEAN_PATH")).map(String::as_str),
    )
}

fn try_resolve_remote_lean_path_impl(
    canon_dir: &ProjectDir,
    env_lean_path: Option<&str>,
) -> Result<String> {
    let caller_lp = crate::module_builder::caller_lean_path_utf8()?;
    let mut parts = Vec::new();
    // The collector validated each entry as it collected it; only existing dirs serve
    // (a remote path answers for a project as it stands, not as a build would make it).
    for (dir, s) in collect_project_lean_lib_dirs(canon_dir)? {
        if dir.exists() && !parts.contains(&s) {
            parts.push(s);
        }
    }
    let mut push_part = |pb: PathBuf, require_exists: bool| -> Result<()> {
        if !require_exists || pb.exists() {
            let s = crate::module_builder::path_to_utf8_lean_path_entry(&pb)?;
            if !parts.contains(&s) {
                parts.push(s);
            }
        }
        Ok(())
    };
    // The anchor base is read once and tolerantly, as in `merge_caller_lean_path_entries`:
    // all-absolute entries never need it, and a relative entry under an unreadable cwd
    // still fails inside the anchor.
    let anchor_base = crate::module_builder::default_lean_path_anchor_cwd()
        .ok()
        .flatten();
    let mut push_lp = |lp: &str, require_exists: bool| -> Result<()> {
        for path in crate::module_builder::split_lean_path_entries(std::ffi::OsStr::new(lp)) {
            push_part(
                crate::module_builder::anchor_lean_path_entry_with_base(
                    path,
                    anchor_base.as_deref(),
                )?,
                require_exists,
            )?;
        }
        Ok(())
    };
    // The two sources split on existence on purpose: caller entries must exist, while the
    // `env_lean_path` entries push verbatim, since a cached row carries declared-but-unbuilt
    // dirs by design (`push_declared_lean`). That value is a cache-form row's `LEAN_PATH` or
    // a served map's, and a served map's also holds the caller entries its serve merged,
    // which this pass pushes even where the caller pass dropped them as absent. The cold
    // collector above filters on existence and never adds the toolchain, so a warm or
    // served answer differs from a cold one on not-yet-built declared dirs, entries
    // deleted since the row was written, absent caller entries, and the toolchain's
    // `lib/lean`.
    if let Some(ref lp) = caller_lp {
        push_lp(lp, true)?;
    }
    if let Some(lp) = env_lean_path {
        push_lp(lp, false)?;
    }
    Ok(parts.join(":"))
}

/// A remote-path build that falls to the NUL sentinel says why, since the sentinel's
/// consumers fail later with a generic nul-byte error. Keyed per (dir, cause): in a
/// long-lived daemon the cause can change between requests.
fn warn_remote_sentinel_once(dir: &Path, e: &anyhow::Error) {
    static WARNED: crate::module_builder::WarnOnce = crate::module_builder::WarnOnce::new();
    if WARNED.first_time(
        format!("{:?}\u{0}{e:#}", dir.as_os_str()),
        "remote-sentinel",
    ) {
        // The cause can carry caller-supplied entry text, so it is cut like any caller value
        // a warning echoes.
        let cause = format!("{e:#}");
        eprintln!(
            "[turbo-lean] warning: serving the remote search-path SENTINEL for `{}`: {}{}",
            dir.display(),
            crate::module_builder::warn_echo(&cause),
            crate::module_builder::warn_echo_note(&cause)
        );
    }
}

pub(crate) fn resolve_remote_lean_path(
    canon_dir: &Path,
    env_vars: Option<&HashMap<String, String>>,
) -> String {
    try_resolve_remote_lean_path(canon_dir, env_vars).unwrap_or_else(|e| {
        warn_remote_sentinel_once(canon_dir, &e);
        crate::module_builder::INVALID_LEAN_PATH_SENTINEL.to_string()
    })
}

/// The remote lean path from a warm cache row's `LEAN_PATH` string, without a spawn. The
/// caller reads it once through `cache_form_lean_path`, so the hit flag and the serve come
/// from the same read.
pub(crate) fn resolve_remote_lean_path_from_cache_form(
    canon_dir: &ProjectDir,
    cache_form_lean_path: Option<&str>,
) -> String {
    try_resolve_remote_lean_path_impl(canon_dir, cache_form_lean_path).unwrap_or_else(|e| {
        warn_remote_sentinel_once(canon_dir, &e);
        crate::module_builder::INVALID_LEAN_PATH_SENTINEL.to_string()
    })
}

/// The one store-backed remote-path read the single-shot checkers share: the checked cache
/// row (when the store opened warm) feeding the resolve above. The bool is "the checked row
/// contributed to a resolve that succeeded". The key derives as the row's writer derived it
/// (`absolute_project_dir`); a dir the rule rejects answers no-hit plus the sentinel, with
/// the cause printed. A row the store reads as unreadable is healed by the resolvers' one
/// heal (`read_lake_env_row`) and reads as no cached path, so an `Err` here is a real
/// SQLite failure and propagates.
pub(crate) fn remote_lean_path_from_store(
    store: &TurboStore,
    canon_dir: &Path,
    db_warm_on_open: bool,
) -> Result<(bool, String)> {
    let canon_dir = match absolute_project_dir(canon_dir) {
        Ok(d) => d,
        Err(e) => {
            warn_remote_sentinel_once(canon_dir, &e);
            return Ok((
                false,
                crate::module_builder::INVALID_LEAN_PATH_SENTINEL.to_string(),
            ));
        }
    };
    let cached_lean_path = if db_warm_on_open {
        let project_key = LakeEnvKey::for_dir(&canon_dir);
        read_lake_env_row(store, &project_key, &canon_dir)?
            .as_ref()
            .and_then(|row| row.cache_form_lean_path().map(str::to_owned))
    } else {
        None
    };
    let path = resolve_remote_lean_path_from_cache_form(&canon_dir, cached_lean_path.as_deref());
    let hit = cached_lean_path.is_some() && !crate::module_builder::is_invalid_lean_path(&path);
    Ok((hit, path))
}

#[cfg(test)]
pub(crate) fn compute_shard_key(toolchain: &str, shard: &splitter::TheoremShard) -> String {
    compute_shard_key_with_args(toolchain, shard, &[], None)
}

/// The theorem-shard store key. Its domain is two shapes: a 64-hex blake3, or, for a shard
/// whose `prefix_env_hash` carries the degrade marker, that marker and its reason tag
/// re-prepended onto the hex (the hash would otherwise destroy the marker), which the
/// store's publish entrance refuses through `key_carries_degrade`.
pub(crate) fn compute_shard_key_with_args(
    toolchain: &str,
    shard: &splitter::TheoremShard,
    lean_args: &[String],
    kernel_audit_digest: Option<&str>,
) -> String {
    let mut key_hasher = blake3::Hasher::new();
    // v10: the non-standard kernel-audit digest is bound into the key (roadmap G1a), so a verdict
    // from one kernel engine is never served to a run that selected another; the bump retires
    // rows a con-leche-only run cached under the standard-kernel domain.
    // The verifier provenance versions are bound too, so pre-replay receipts never match
    // and any later scanner/replay bump retires every older receipt.
    key_hasher.update(b"theorem-shard-v10:");
    key_hasher.update(crate::TURBO_LEAN_BUILD_EPOCH.as_bytes());
    key_hasher.update(b":");
    key_hasher.update(&crate::zygote::ZYGOTE_SCANNER_VERSION.to_le_bytes());
    key_hasher.update(&crate::zygote::ZYGOTE_REPLAY_VERSION.to_le_bytes());
    key_hasher.update(toolchain.as_bytes());
    key_hasher.update(b":");
    key_hasher.update(shard.prefix_env_hash.as_bytes());
    key_hasher.update(b":");
    key_hasher.update(shard.stmt_hash.as_bytes());
    key_hasher.update(b":");
    key_hasher.update(shard.proof_hash.as_bytes());
    if let Some(d) = kernel_audit_digest {
        key_hasher.update(b":kernel_audit:");
        key_hasher.update(d.as_bytes());
    }
    // A shard accepted under a wider axiom allowlist is no cache hit under the default one.
    let allowed = splitter::allowed_axioms();
    if allowed.len() > splitter::STANDARD_AXIOMS.len() {
        key_hasher.update(b":axioms:");
        key_hasher.update(allowed.join(",").as_bytes());
    }
    if let Some(ad) = crate::module_builder::effective_lean_args_digest(lean_args) {
        key_hasher.update(b":opts:");
        key_hasher.update(ad.as_bytes());
    }
    for (tag, env_key) in [
        ("csimp", "TURBO_LEAN_ALLOWED_CSIMP"),
        ("unsafe", "TURBO_LEAN_ALLOWED_UNSAFE"),
        ("impl_by", "TURBO_LEAN_ALLOWED_IMPLEMENTED_BY"),
        ("ffi", "TURBO_LEAN_ALLOWED_FFI"),
        ("ffi_cache_sources", crate::splitter::FFI_CACHE_SOURCES_ENV),
        ("host_effects", crate::splitter::TRUSTED_HOST_EFFECTS_ENV),
        ("trust_pure_elab", crate::splitter::TRUSTED_PURE_ELAB_ENV),
    ] {
        if let Ok(val) = std::env::var(env_key) {
            let trimmed = val.trim();
            if !trimmed.is_empty() {
                key_hasher.update(b":");
                key_hasher.update(tag.as_bytes());
                key_hasher.update(b":");
                key_hasher.update(trimmed.as_bytes());
            }
        }
    }
    let key = key_hasher.finalize().to_hex().to_string();
    // A degraded shard identity stays visible on the key: the hash above would destroy the
    // marker, so it is re-applied with its reason tag, and the store's publish entrance
    // refuses marker-carrying keys. (The fission key concatenates `prefix_env_hash`
    // verbatim, so it needs no such carry.)
    // One read answers both questions, whether the marker is there and which reason it
    // carries (`key_carries_degrade` is this reader's `is_some()`).
    if let Some(reason) = super::cache::degrade_reason_in(&shard.prefix_env_hash) {
        return format!(
            "{}:{reason}:{key}",
            super::cache::INVALID_SEARCH_DIRS_PREFIX
        );
    }
    key
}

pub(crate) fn par_map_indexed<T: Send, F: Fn(usize) -> T + Sync>(
    len: usize,
    min_parallel: usize,
    max_workers: usize,
    f: F,
) -> Vec<T> {
    if len < min_parallel {
        return (0..len).map(f).collect();
    }
    let workers = max_workers.min(len).max(1);
    let next_idx = std::sync::atomic::AtomicUsize::new(0);
    let f_ref = &f;
    let chunks: Vec<Vec<(usize, T)>> = std::thread::scope(|s| {
        let mut handles = Vec::with_capacity(workers);
        for _ in 0..workers {
            let next_ref = &next_idx;
            handles.push(s.spawn(move || {
                let mut local = Vec::new();
                loop {
                    let i = next_ref.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    if i >= len {
                        break;
                    }
                    local.push((i, f_ref(i)));
                }
                local
            }));
        }
        handles
            .into_iter()
            .map(|h| h.join().unwrap_or_else(|p| std::panic::resume_unwind(p)))
            .collect()
    });
    let mut indexed: Vec<(usize, T)> = chunks.into_iter().flatten().collect();
    indexed.sort_unstable_by_key(|(i, _)| *i);
    indexed.into_iter().map(|(_, v)| v).collect()
}

/// Read `.lean` source files in parallel across worker threads while preserving input order.
pub(crate) fn read_lean_files_parallel(paths: &[PathBuf]) -> Vec<(PathBuf, String)> {
    let workers = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(4);
    par_map_indexed(paths.len(), 8, workers, |i| {
        (
            paths[i].clone(),
            fs::read_to_string(&paths[i]).unwrap_or_default(),
        )
    })
}

/// Stat `.lean` files in parallel across worker threads while preserving input order.
pub(crate) fn stat_lean_files_parallel(paths: &[PathBuf]) -> Vec<Option<(String, i64, i64, i64)>> {
    let workers = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(4);
    par_map_indexed(paths.len(), 16, workers, |i| {
        fs::metadata(&paths[i]).ok().map(|m| {
            let (ms, mn, sz) = TurboStore::extract_file_stat_tuple(&m);
            (paths[i].to_string_lossy().to_string(), ms, mn, sz)
        })
    })
}

#[allow(dead_code)]
pub(crate) fn parse_header_imports(src: &str) -> Vec<String> {
    crate::module_builder::parse_header_imports(src)
}

pub(crate) fn infer_project_dir_from_lean_file(path: &Path) -> PathBuf {
    let start_dir = if path.is_file() {
        path.parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."))
    } else if path.as_os_str().is_empty() {
        Path::new(".")
    } else {
        path
    };
    let mut cur = Some(start_dir);
    while let Some(dir) = cur {
        if dir.join("lakefile.lean").exists()
            || dir.join("lakefile.toml").exists()
            || dir.join("lake-manifest.json").exists()
            || dir.join("lean-toolchain").exists()
            || dir.join(".lake").is_dir()
        {
            return dir.to_path_buf();
        }
        cur = dir.parent().filter(|p| !p.as_os_str().is_empty());
    }
    start_dir.to_path_buf()
}

#[cfg(test)]
mod slice1b_leanpath_tests {
    use super::*;
    use crate::module_builder::{
        anchor_lean_path_str, caller_lean_path_utf8, resolve_import_site,
        resolve_olean_along_search_dirs, resolve_project_config, split_lean_path_entries,
        try_build_lean_search_path, try_trusted_lean_path_dirs, ImportSite, ScopedCallerEnvGuard,
    };

    /// `CACHE_FORM_KEYS` and `ToolchainExecutables::apply_env` cannot drift: a key
    /// `apply_env` inserts that the list lacks would fail every fresh resolve.
    /// Toolchain-free: `apply_env` only formats the paths it is handed.
    #[test]
    fn cache_form_keys_match_the_spawn_inserts() {
        let tools = crate::module_builder::ToolchainExecutables {
            lean: PathBuf::from("/x/bin/lean"),
            lake: PathBuf::from("/x/bin/lake"),
            leanc: PathBuf::from("/x/bin/leanc"),
        };
        let mut m = HashMap::new();
        tools.apply_env(&mut m);
        let mut applied: Vec<&str> = m.keys().map(String::as_str).collect();
        applied.sort_unstable();
        let mut expected: Vec<&str> = CACHE_FORM_KEYS
            .iter()
            .copied()
            .filter(|k| !matches!(*k, "LEAN_PATH" | "LEAN_SRC_PATH" | "LD_LIBRARY_PATH"))
            .collect();
        expected.sort_unstable();
        assert_eq!(
            applied, expected,
            "apply_env's inserts and CACHE_FORM_KEYS must name the same tool keys"
        );
    }

    /// `absolute_project_dir` never returns a relative path: every entry a spawn mints
    /// derives from its value, and a relative one would be cached raw and then rejected on
    /// every hit (the serve rule is absolute-only).
    #[test]
    fn absolute_project_dir_never_returns_relative() -> Result<()> {
        // The session root binds before the env lock: its first use takes the lock.
        let fixture_root = crate::pack::tests::session_fixture_root();
        let _g = crate::pack::tests::env_test_lock().lock().unwrap_or_else(|e| e.into_inner());
        // The anchor arm keys on TURBO_LEAN_DAEMON: an ambient daemon var would turn the
        // ordinary-process arm (cwd-anchored) into the unscoped-daemon arm (no anchor)
        // and fail the relative-path cases below for the wrong reason.
        let _restore_dm = crate::pack::tests::ScopedEnvVar::unset("TURBO_LEAN_DAEMON");
        let dir = fixture_root.join(format!("s1b-absdir-{}", crate::pack::next_tmp_id()));
        fs::create_dir_all(&dir)?;
        let _cleanup = crate::pack::tests::RemoveOnDrop(dir.clone());
        let base = dir.canonicalize()?;
        // An EMPTY path is refused outright: `cwd.join("")` would adopt the cwd as the
        // project under a trailing-separator key spelling.
        assert!(
            format!(
                "{:#}",
                absolute_project_dir(Path::new("")).expect_err("an empty project dir was accepted")
            )
            .contains("project dir is empty"),
            "the empty-path refusal must name itself"
        );
        // An existing dir canonicalizes.
        assert_eq!(absolute_project_dir(&base)?.as_path(), base.as_path());
        // A missing relative path is absolutized against the cwd instead of passing through.
        let cwd_guard = crate::pack::tests::ScopedCwd::new()?;
        std::env::set_current_dir(&base)?;
        let out = absolute_project_dir(Path::new("no-such-proj"))?;
        assert!(out.is_absolute(), "got relative: {}", out.display());
        assert_eq!(out.as_path(), base.join("no-such-proj").as_path());
        // A missing ABSOLUTE path passes through as itself.
        assert_eq!(
            absolute_project_dir(&base.join("also-missing"))?.as_path(),
            base.join("also-missing").as_path()
        );
        // A missing relative path under a DELETED cwd fails closed instead of minting a
        // relative project root.
        let doomed = base.join("doomed");
        fs::create_dir_all(&doomed)?;
        std::env::set_current_dir(&doomed)?;
        fs::remove_dir(&doomed)?;
        let err = absolute_project_dir(Path::new("no-such-proj"));
        drop(cwd_guard);
        assert!(
            format!("{:#}", err.expect_err("deleted cwd must fail closed"))
                .contains("no absolute Lake env can be built")
        );
        // The cache key derives through the same rule: a relative, nonexistent dir keyed
        // from two cwds yields two keys, since the key is cut from the absolutized spelling.
        let cwd_a = base.join("relkey-a");
        let cwd_b = base.join("relkey-b");
        fs::create_dir_all(&cwd_a)?;
        fs::create_dir_all(&cwd_b)?;
        let cwd_guard2 = crate::pack::tests::ScopedCwd::new()?;
        std::env::set_current_dir(&cwd_a)?;
        let key_a = LakeEnvKey::for_dir(&absolute_project_dir(Path::new("relkey-nonexistent"))?);
        std::env::set_current_dir(&cwd_b)?;
        let key_b = LakeEnvKey::for_dir(&absolute_project_dir(Path::new("relkey-nonexistent"))?);
        drop(cwd_guard2);
        assert_ne!(
            key_a.as_str(),
            key_b.as_str(),
            "a relative project dir resolved from two cwds must key separately"
        );
        // And the converse: spellings of ONE existing dir that differ before the mint key
        // one row, since the key is cut from the mint: the relative spelling from inside the
        // dir, and a symlink to it.
        let absolute_key = LakeEnvKey::for_dir(&absolute_project_dir(&base)?);
        let cwd_guard3 = crate::pack::tests::ScopedCwd::new()?;
        std::env::set_current_dir(&base)?;
        let relative_key = LakeEnvKey::for_dir(&absolute_project_dir(Path::new("."))?);
        drop(cwd_guard3);
        assert_eq!(
            relative_key.as_str(),
            absolute_key.as_str(),
            "the relative spelling from inside the dir must key the absolute one's row"
        );
        let real_dir = base.join("spelling-real");
        let link_dir = base.join("spelling-link");
        fs::create_dir_all(&real_dir)?;
        std::os::unix::fs::symlink(&real_dir, &link_dir)?;
        assert_eq!(
            LakeEnvKey::for_dir(&absolute_project_dir(&link_dir)?).as_str(),
            LakeEnvKey::for_dir(&absolute_project_dir(&real_dir)?).as_str(),
            "a symlinked spelling must key its target's row"
        );
        assert_ne!(
            LakeEnvKey::for_dir(&absolute_project_dir(&real_dir)?).as_str(),
            absolute_key.as_str(),
            "control: two different dirs key two rows"
        );
        // A project path carrying `:` fails up front with the real cause.
        let bad = base.join("we:ird");
        fs::create_dir_all(&bad)?;
        let msg = format!(
            "{:#}",
            absolute_project_dir(&bad)
                .expect_err("a `:` in the project path must fail up front")
        );
        assert!(
            msg.contains("path-list separator") && msg.contains("`:`"),
            "{msg}"
        );
        assert!(msg.contains("we:ird"), "the message must name the path: {msg}");
        // The REMOTE builder runs the same up-front rule: its daemon-arm caller hands it a
        // dir that never passed through `absolute_project_dir`.
        let remote_msg = format!(
            "{:#}",
            try_resolve_remote_lean_path(&bad, None)
                .expect_err("the remote builder must refuse a `:` project dir up front")
        );
        assert!(
            remote_msg.contains("project dir") && remote_msg.contains("we:ird"),
            "{remote_msg}"
        );
        // `;` passes the front door: Lean tolerates it, and only the LD_LIBRARY_PATH pushes
        // drop such entries.
        let semi = base.join("we;ird");
        fs::create_dir_all(&semi)?;
        assert_eq!(absolute_project_dir(&semi)?.as_path(), semi.as_path());
        // A non-UTF-8 project path fails up front the same way. Linux-only, not cfg(unix):
        // macOS filesystems refuse the non-UTF-8 fixture name.
        #[cfg(target_os = "linux")]
        {
            use std::os::unix::ffi::OsStrExt;
            let bad_utf8 = base.join(std::ffi::OsStr::from_bytes(b"non-utf8-\xFF-proj"));
            fs::create_dir_all(&bad_utf8)?;
            let msg = format!(
                "{:#}",
                absolute_project_dir(&bad_utf8)
                    .expect_err("a non-UTF-8 project path must fail up front")
            );
            assert!(msg.contains("not valid UTF-8"), "{msg}");
            assert!(msg.contains("derives from it"), "{msg}");
        }
        Ok(())
    }

    /// `try_build_lean_search_path`, the module-compile `LD_LIBRARY_PATH` builder, splits
    /// inherited entries: valid absolute ones and loader tokens are kept, non-UTF-8 and
    /// relative ones (`.`, `lib`, a lone space) dropped, and one bad byte never empties the
    /// whole value.
    #[cfg(unix)]
    #[test]
    fn build_lean_search_path_keeps_valid_inherited_ld_entries_beside_non_utf8_ones() -> Result<()> {
        use std::os::unix::ffi::OsStrExt;
        // Bound before the env lock: `session_fixture_root` takes that lock on first use.
        let fixture_root = crate::pack::tests::session_fixture_root();
        let dir = fixture_root.join(format!("ld-inh-{}", crate::pack::next_tmp_id()));
        fs::create_dir_all(dir.join("keepme"))?;
        let _cleanup = crate::pack::tests::RemoveOnDrop(dir.clone());
        fs::write(dir.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::write(
            dir.join("lakefile.toml"),
            "name = \"app\"\ndefaultTargets = [\"App\"]\n[[lean_lib]]\nname = \"App\"\n",
        )?;
        fs::write(dir.join("App.lean"), "def appValue : Nat := 1\n")?;
        let dir = dir.canonicalize()?;
        let _env_guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let _restore_lp = crate::pack::tests::ScopedEnvVar::unset("LEAN_PATH");
        let _restore_dm = crate::pack::tests::ScopedEnvVar::unset("TURBO_LEAN_DAEMON");
        let _restore_ld = crate::pack::tests::ScopedEnvVar::unset("LD_LIBRARY_PATH");
        if !crate::pack::tests::skip_unless_toolchain(&dir) {
            return Ok(());
        }
        let cfg = resolve_project_config(&dir)?;
        let (_, control_ld) = try_build_lean_search_path(&cfg, false)?;
        assert!(
            !control_ld.contains(char::REPLACEMENT_CHARACTER),
            "control: {control_ld}"
        );
        let keep_dir = dir.join("keepme");
        let mut inherited = keep_dir.as_os_str().as_bytes().to_vec();
        inherited.extend_from_slice(b":.:lib: :$ORIGIN/../lib:");
        inherited.extend_from_slice(dir.as_os_str().as_bytes());
        inherited.extend_from_slice(b"/inh_\xff");
        std::env::set_var("LD_LIBRARY_PATH", std::ffi::OsStr::from_bytes(&inherited));
        let (_, mixed_ld) = try_build_lean_search_path(&cfg, false)?;
        assert!(
            std::env::split_paths(&mixed_ld).any(|p| p == keep_dir),
            "the valid inherited entry must be kept: {mixed_ld}"
        );
        assert!(
            !mixed_ld.contains(char::REPLACEMENT_CHARACTER),
            "the non-UTF-8 inherited entry must be dropped, not converted: {mixed_ld}"
        );
        for rel in [".", "lib", " "] {
            assert!(
                !std::env::split_paths(&mixed_ld).any(|p| p == Path::new(rel)),
                "the relative inherited entry {rel:?} must be dropped: {mixed_ld}"
            );
        }
        assert!(
            mixed_ld.split(':').any(|s| s == "$ORIGIN/../lib"),
            "a loader-token inherited entry must be kept: {mixed_ld}"
        );
        // The untrusted builder ignores inherited values entirely, valid or not.
        let (_, untrusted_ld) = try_build_lean_search_path(&cfg, true)?;
        assert!(
            !std::env::split_paths(&untrusted_ld).any(|p| p == keep_dir),
            "untrusted builds must not take inherited entries: {untrusted_ld}"
        );
        Ok(())
    }

    #[test]
    fn end_to_end_lean_path_utf8_symlink_cwd_and_daemon_mcp_isolation() -> Result<()> {
        use std::os::unix::ffi::OsStrExt;
        let _g = crate::pack::tests::env_test_lock().lock().unwrap_or_else(|e| e.into_inner());
        // Drop guards, not trailing restore statements: a panicking assert inside the body
        // must not leak LEAN_PATH, TURBO_LEAN_DAEMON or the cwd into the tests that recover
        // the poisoned lock and run after this one.
        let _restore_lp = crate::pack::tests::ScopedEnvVar::unset("LEAN_PATH");
        let _restore_dm = crate::pack::tests::ScopedEnvVar::unset("TURBO_LEAN_DAEMON");
        let cwd_guard = crate::pack::tests::ScopedCwd::new()?;
        let dir = std::env::temp_dir().join(format!("s1b-lp-{}-{}", std::process::id(), crate::pack::next_tmp_id()));
        fs::create_dir_all(dir.join("app/shadow"))?;
        fs::create_dir_all(dir.join("caller/ext"))?;
        let base = dir.canonicalize()?;
        let (root, caller) = (base.join("app"), base.join("caller"));
        fs::write(root.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::write(root.join("lakefile.toml"), "name = \"app\"\ndefaultTargets = [\"App\"]\n[[lean_lib]]\nname = \"App\"\n")?;
        fs::write(root.join("App.lean"), "import Std\ntheorem t : True := trivial\n")?;
        fs::write(root.join("shadow/Std.olean"), b"proj-rogue")?;
        fs::write(caller.join("ext/Std.olean"), b"caller-ext")?;
        let (decoy, shadow, lit, link_bad, hop2) = (base.join("s_\u{FFFD}"), base.join("shadow"), base.join(" literal "), base.join("link_bad"), base.join("hop2"));
        for d in [&decoy, &shadow, &lit] { fs::create_dir_all(d)?; fs::write(d.join("Std.olean"), b"rogue")?; }
        let mut raw = base.as_os_str().as_bytes().to_vec();
        raw.extend_from_slice(b"/s_\xff");
        let raw_pb = PathBuf::from(std::ffi::OsStr::from_bytes(&raw));
        fs::create_dir_all(&raw_pb)?;
        std::os::unix::fs::symlink(&raw_pb, &link_bad)?;
        std::os::unix::fs::symlink(&link_bad, &hop2)?;
        let res = (|| -> Result<()> {
            let cfg = resolve_project_config(&root)?;
            let mut store = TurboStore::open(Some(&base.join("store")))?;
            let sym_lp = std::ffi::OsString::from(format!("{}:{}", hop2.display(), shadow.display()));
            for bad_lp in [std::ffi::OsStr::from_bytes(&raw).to_os_string(), sym_lp] {
                std::env::set_var("LEAN_PATH", &bad_lp);
                for msg in [
                    format!("{:#}", try_trusted_lean_path_dirs(&cfg).expect_err("a non-UTF-8 LEAN_PATH entry was accepted")),
                    format!("{:#}", try_build_lean_search_path(&cfg, false).expect_err("a non-UTF-8 LEAN_PATH entry was accepted")),
                    format!("{:#}", try_resolve_remote_lean_path(&root, None).expect_err("a non-UTF-8 LEAN_PATH entry was accepted")),
                ] {
                    assert!(msg.contains("non-UTF8 LEAN_PATH is unsupported"), "{msg}");
                }
                // No serve-sequence drive here: the caller read fails first for both bad
                // values, so a sequence would never reach the serve body.
                assert!(resolve_remote_lean_path(&root, None).contains('\0'));
                assert!(crate::zygote::try_resolve_zygote_context(&cfg.toolchain, &format!("{}:{}", link_bad.display(), shadow.display()), &HashMap::new(), &cfg.lean_bin, "Std").is_err());
                assert!(anchor_lean_path_str(&format!("{}:{}", link_bad.display(), shadow.display()), Some(&caller)).is_err());
                assert!(matches!(resolve_import_site(&cfg, "Std"), ImportSite::Unresolved));
                assert!(crate::check::run_check_command_with_options(&mut store, false, true, root.join("App.lean"), None, root.clone(), None, false, None, true, false).is_err());
                assert!(crate::lake_build::run_build_command_with_diagnostics_and_audit(&mut store, true, vec![], root.clone(), "trusted".into(), 1, true, None, true).is_err());
            }
            // BF-S1-2 + BF-S1b-2: caller cwd vs project_dir anchoring & daemon relative rejection
            std::env::set_current_dir(&caller)?;
            std::env::set_var("LEAN_PATH", "shadow");
            assert!(try_trusted_lean_path_dirs(&cfg)?.is_empty() && matches!(resolve_import_site(&cfg, "Std"), ImportSite::Toolchain));
            assert_eq!(anchor_lean_path_str("shadow", Some(&caller))?, caller.join("shadow").display().to_string());
            // A `:`-carrying BASE fails closed: anchoring is the only way a split entry
            // can regain a separator, and the join would silently fragment it back out.
            assert!(anchor_lean_path_str("rel", Some(Path::new("/base:colon"))).is_err());
            assert!(anchor_lean_path_str("shadow", None).is_err());
            std::env::set_var("LEAN_PATH", "ext");
            assert_eq!(try_trusted_lean_path_dirs(&cfg)?, vec![caller.join("ext")]);
            assert!(matches!(resolve_import_site(&cfg, "Std"), ImportSite::Prebuilt(p) if p == caller.join("ext/Std.olean")));
            // BF-S1b-1: daemon mode ignores ambient std::env LEAN_PATH while ScopedCallerEnvGuard forwards MCP caller LEAN_PATH
            std::env::set_var("TURBO_LEAN_DAEMON", "1");
            std::env::set_var("LEAN_PATH", &shadow);
            assert_eq!(caller_lean_path_utf8()?, None);
            assert!(crate::zygote::try_resolve_zygote_context(&cfg.toolchain, "ext", &HashMap::new(), &cfg.lean_bin, "Std").is_err());
            let with_cwd = HashMap::from([("TURBO_LEAN_CALLER_CWD".into(), caller.display().to_string())]);
            let zctx = crate::zygote::try_resolve_zygote_context(&cfg.toolchain, "ext", &with_cwd, &cfg.lean_bin, "Std")?;
            assert!(zctx.lean_path.contains(&caller.join("ext").display().to_string()) && !zctx.lean_path.contains(&shadow.display().to_string()));
            {
                let _mcp_guard = ScopedCallerEnvGuard::new(crate::module_builder::ScopedCallerEnv {
                    lean_path: Some("ext".into()),
                    ld_library_path: None,
                    lean_stack_size_kb: None,
                    caller_cwd: Some(caller.clone()),
                });
                assert_eq!(caller_lean_path_utf8()?, Some(caller.join("ext").display().to_string()));
                assert_eq!(try_trusted_lean_path_dirs(&cfg)?, vec![caller.join("ext")]);
            }
            std::env::remove_var("TURBO_LEAN_DAEMON");
            std::env::set_current_dir(cwd_guard.original())?;
            // BF-W1: whitespace preservation
            std::env::set_var("LEAN_PATH", format!(" {} ", shadow.display()));
            assert!(try_trusted_lean_path_dirs(&cfg)?.is_empty());
            let (lp, _) = try_build_lean_search_path(&cfg, false)?;
            let dirs: Vec<_> = split_lean_path_entries(std::ffi::OsStr::new(&lp)).collect();
            assert!(!dirs.contains(&shadow) && resolve_olean_along_search_dirs(&dirs, "Std") == Some(cfg.toolchain_lib_lean.join("Std.olean")));
            std::env::set_var("LEAN_PATH", &lit);
            assert_eq!(try_trusted_lean_path_dirs(&cfg)?, vec![lit.clone()]);
            assert_eq!(crate::pack::resolve_server_lean_env_and_bin(&store, &cfg.toolchain, "")?.0.get("LEAN_PATH").map(String::as_str), Some(""));
            std::env::set_var("LEAN_PATH", &shadow);
            assert!(!crate::zygote::try_resolve_zygote_context(&cfg.toolchain, "", &HashMap::from([("LEAN_PATH".into(), String::new())]), &cfg.lean_bin, "Std")?.lean_path.contains(&shadow.display().to_string()));
            fs::create_dir_all(root.join(".lake/build/lib/lean"))?;
            assert!(try_resolve_remote_lean_path(&root, None)?.starts_with(&format!("{}:", root.join(".lake/build/lib/lean").display())));
            Ok(())
        })();
        drop(cwd_guard);
        let _ = fs::remove_dir_all(&base);
        res
    }
}

#[cfg(test)]
mod cache_form_mint_tests {
    use super::*;

    /// The cache-form value is minted only by its check, in every build: a map the rule
    /// refuses yields no `CacheFormLakeEnv`, so it cannot reach `put_lake_env`. Control: a
    /// map in the cache form mints, and the value carries that map.
    #[test]
    fn a_map_the_cache_form_refuses_cannot_be_minted() {
        let good: HashMap<String, String> = [
            ("LEAN_PATH", "/cache-form/lib"),
            ("LEAN_SRC_PATH", "/cache-form/src"),
            ("LD_LIBRARY_PATH", ""),
        ]
        .into_iter()
        .map(|(k, v)| (k.to_string(), v.to_string()))
        .collect();
        let minted = CacheFormLakeEnv::check(&good).expect("control: a cache-form map mints");
        assert_eq!(minted.as_map(), &good);
        let mut foreign = good.clone();
        foreign.insert("FOREIGN_VAR".to_string(), "x".to_string());
        let mut relative = good.clone();
        relative.insert("LEAN_PATH".to_string(), "rel/lib".to_string());
        let mut missing = good.clone();
        missing.remove("LEAN_SRC_PATH");
        for (case, map) in [("a foreign key", foreign), ("a relative entry", relative), ("a missing variable", missing)] {
            assert!(CacheFormLakeEnv::check(&map).is_err(), "{case} must not mint");
        }
    }
}

#[cfg(test)]
mod discard_warning_needle_tests {
    use super::*;

    /// `tests/daemon_lifecycle.rs` builds against the binary alone, so it matches the discard
    /// warnings by a literal copy of `LAKE_ENV_DISCARD_WARNING`; this pins that copy, so a
    /// reworded prefix fails here, by name, before the CLI test's no-discard check matches a
    /// prefix outside the binary's output.
    #[test]
    fn lake_env_discard_warning_is_the_cli_test_needle() {
        assert_eq!(
            LAKE_ENV_DISCARD_WARNING, "[turbo-lean] warning: discarding",
            "the discard prefix moved; move LAKE_ENV_DISCARD_NEEDLE in tests/daemon_lifecycle.rs with it"
        );
    }
}
