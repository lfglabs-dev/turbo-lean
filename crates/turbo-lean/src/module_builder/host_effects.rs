use super::*;

pub(crate) fn purge_elab_host_effect_artifacts_in_closure(
    cfg: &ProjectConfig,
    seeds: &[String],
) -> Result<bool> {
    let mut visited = HashSet::new();
    let mut postorder: Vec<DiscoveredModuleSpec> = Vec::new();
    let mut stack: Vec<(DiscoveredModuleSpec, bool)> = seeds
        .iter()
        .filter_map(|imp| {
            let site = match resolve_importable_module_in_package(&cfg.root_pkg, true, imp) {
                Some(rs) => ImportSite::Module(Box::new(rs)),
                None => resolve_import_site(cfg, imp),
            };
            match site {
                ImportSite::Module(spec) => Some((*spec, false)),
                _ => None,
            }
        })
        .collect();
    while let Some((spec, expanded)) = stack.pop() {
        let key = (spec.pkg_root.clone(), spec.module_name.clone());
        if expanded {
            postorder.push(spec);
            continue;
        }
        if !visited.insert(key) {
            continue;
        }
        let sub_imps = fs::read_to_string(&spec.src_path)
            .ok()
            .map(|s| parse_header_info(&s))
            .filter(|h| h.header_error.is_none())
            .map(|h| h.imports)
            .unwrap_or_default();
        stack.push((spec, true));
        for sub in sub_imps {
            let site = match resolve_importable_module_in_package(&cfg.root_pkg, true, &sub) {
                Some(rs) => ImportSite::Module(Box::new(rs)),
                None => resolve_import_site(cfg, &sub),
            };
            if let ImportSite::Module(sub_spec) = site {
                if !visited.contains(&(sub_spec.pkg_root.clone(), sub_spec.module_name.clone())) {
                    stack.push((*sub_spec, false));
                }
            }
        }
    }
    let mut tainted: HashSet<(PathBuf, String)> = HashSet::new();
    // Taint is computed for the whole closure before anything is deleted, so a fail-closed bail on
    // an external module never leaves a half-purged build tree behind.
    let mut to_purge: Vec<DiscoveredModuleSpec> = Vec::new();
    for spec in postorder {
        let Ok(src_raw) = fs::read_to_string(&spec.src_path) else {
            tainted.insert((spec.pkg_root.clone(), spec.module_name.clone()));
            to_purge.push(spec);
            continue;
        };
        let hdr = parse_header_info(&src_raw);
        let imp_tainted = hdr.header_error.is_some()
            || hdr.imports.iter().any(|sub| {
                let site = match resolve_importable_module_in_package(&cfg.root_pkg, true, sub) {
                    Some(rs) => ImportSite::Module(Box::new(rs)),
                    None => resolve_import_site(cfg, sub),
                };
                match site {
                    ImportSite::Module(sub_spec) => {
                        tainted.contains(&(sub_spec.pkg_root, sub_spec.module_name))
                    }
                    _ => false,
                }
            });
        if imp_tainted || spec_source_has_disallowed_elab_host_effects(cfg, &spec, &src_raw) {
            tainted.insert((spec.pkg_root.clone(), spec.module_name.clone()));
            to_purge.push(spec);
        }
    }
    purge_in_project_or_fail_closed(cfg, &to_purge, true)
}

/// Two-phase purge shared by every host-effect purge: if *any* spec in `to_purge` lies outside the
/// root project, fail closed naming those modules *before* deleting anything (so a rejected check
/// never leaves a half-purged build tree); otherwise delete all their build artifacts.
///
/// External package `.olean`s (`.lake/packages/*`, out-of-tree path deps) are never deleted, and a
/// stale one is never trusted either: Lake's trace cannot observe the host state (environment,
/// files) its elaborators read or the files it embeds, so bypassing the artifact cache would not make
/// Lake re-elaborate it. Returns whether anything was purged (i.e. the Lake cache must be bypassed).
/// `inherits` is set when `to_purge` also holds modules tainted only by importing a tainted one.
fn purge_in_project_or_fail_closed(
    cfg: &ProjectConfig,
    to_purge: &[DiscoveredModuleSpec],
    inherits: bool,
) -> Result<bool> {
    let external: Vec<&DiscoveredModuleSpec> =
        to_purge.iter().filter(|s| !spec_in_project(cfg, s)).collect();
    if !external.is_empty() {
        return Err(external_host_effect_dependency_error(cfg, &external, inherits));
    }
    if !to_purge.is_empty() {
        crate::lake_build::validate_refresh_outputs(cfg, to_purge)?;
    }
    for spec in to_purge {
        crate::lake_build::remove_spec_build_artifacts_checked(spec)?;
    }
    Ok(!to_purge.is_empty())
}

/// Purge the build artifacts of every module in `mods` that embeds files via `include_str` /
/// `include_bin` (which Lake does not trace) and is not covered by a Lake `needs` input target.
/// Unreadable sources count as embedding (fail closed). See [`purge_in_project_or_fail_closed`].
pub(crate) fn purge_untraced_include_str_artifacts(
    cfg: &ProjectConfig,
    mods: &[String],
) -> Result<bool> {
    let to_purge: Vec<DiscoveredModuleSpec> = mods
        .iter()
        .filter(|m| {
            input_bearing_libs_for_module(cfg, m).is_empty()
                && input_bearing_exes_for_module(cfg, m).is_empty()
        })
        .filter_map(|m| {
            resolve_module_in_package(&cfg.root_pkg, true, m).or_else(|| {
                match resolve_import_site(cfg, m) {
                    ImportSite::Module(s) => Some(*s),
                    _ => None,
                }
            })
        })
        .filter(|spec| {
            fs::read_to_string(&spec.src_path)
                .map(|s| source_uses_include_str(&s))
                .unwrap_or(true)
        })
        .collect();
    purge_in_project_or_fail_closed(cfg, &to_purge, false)
}

pub(crate) const READS_HOST_WHY: &str =
    "reads host state (environment variables, files) at elaboration or import time";
pub(crate) const INCLUDE_WHY: &str = "embeds files via `include_str`/`include_bin` that Lake does not trace";
pub(crate) const EXEC_WHY: &str = "executes host effects at elaboration time (elaborators, macros, `run_cmd`)";
/// Root causes spelled out in the error; the rest are only counted.
const MAX_LISTED_ROOT_CAUSES: usize = 10;
/// Bytes of module names printed in the `[host_effects] trust` snippet, so the error stays a few KB.
const MAX_TRUST_SNIPPET_BYTES: usize = 2048;

/// Why a refused external module is refused on its own account.
enum HostEffectCause {
    /// Its source (`why`) cannot be proven host-independent; `[host_effects] trust` can cover it.
    Source(&'static str),
    /// No trust list can admit it (unreadable source or header, `[hygiene] test_modules`).
    Untrustable(&'static str),
    /// Refused by the untraced-`include_str` purge, which never consults `[host_effects] trust`.
    UntracedInclude,
}

/// `[hygiene] test_modules` waiver or negative control: the module is built but never cached.
fn waived_or_negative_control_module(module_name: &str, src_raw: &str) -> bool {
    crate::splitter::hygiene_negative_control_module(module_name)
        || (crate::splitter::hygiene_test_module(module_name)
            && crate::splitter::audit_hygiene(&crate::splitter::strip_lean_comments(src_raw))
                .waived_as_test_module(module_name))
}

/// `None` when `spec` is refused only because it imports a refused module (`inherits` mode).
fn host_effect_cause(
    cfg: &ProjectConfig,
    spec: &DiscoveredModuleSpec,
    inherits: bool,
) -> Option<HostEffectCause> {
    let Ok(src) = fs::read_to_string(&spec.src_path) else {
        return Some(HostEffectCause::Untrustable("source is unreadable"));
    };
    if !inherits {
        return Some(HostEffectCause::UntracedInclude);
    }
    if parse_header_info(&src).header_error.is_some() {
        return Some(HostEffectCause::Untrustable("header cannot be parsed"));
    }
    if !spec_source_has_disallowed_elab_host_effects(cfg, spec, &src) {
        return None;
    }
    if waived_or_negative_control_module(&spec.module_name, &src) {
        return Some(HostEffectCause::Untrustable(
            "is a `[hygiene] test_modules` module, which is never cached",
        ));
    }
    let reads = if is_clean_pinned_external(cfg, spec) {
        crate::splitter::pinned_dep_source_may_read_host_state(&src)
    } else {
        crate::splitter::source_may_read_host_state(&src)
    };
    Some(HostEffectCause::Source(if reads {
        READS_HOST_WHY
    } else if source_uses_include_str(&src) {
        INCLUDE_WHY
    } else {
        EXEC_WHY
    }))
}

fn is_clean_pinned_external(cfg: &ProjectConfig, spec: &DiscoveredModuleSpec) -> bool {
    canonicalize_dir_cached(&spec.pkg_root)
        .is_some_and(|root| pkg_root_is_clean_git_pinned_dep(cfg, &root))
}

/// `(module, package, reason)` of a module refused on its own account.
pub(crate) type RootCause<'a> = (&'a str, &'a str, &'static str);

/// The refused external modules of one refusal, by what can be done about them.
#[derive(Default)]
pub(crate) struct HostEffectRoots<'a> {
    /// In clean git-pinned dependencies: `[host_effects] trust` can admit them.
    pub(crate) trustable: Vec<RootCause<'a>>,
    /// Would be `trustable` if trusted git were available.
    pub(crate) git_blocked: Vec<RootCause<'a>>,
    /// Root project, path or dirty checkouts, unreadable or test modules: trust cannot apply.
    pub(crate) other: Vec<RootCause<'a>>,
    /// Untraced `include_str`: the purge path ignores the trust list.
    pub(crate) untraced: Vec<RootCause<'a>>,
    /// Importers refused only because they import a root cause.
    pub(crate) collateral: usize,
}

/// Fail-closed error for stale or host-state-dependent `.olean`s that live in a dependency checkout
/// (outside the root project). turbo-lean never deletes such artifacts and never trusts them. It
/// separates the modules refused on their own account (root causes) from importers that only
/// inherit the refusal, and says what can actually be done about each case. Diagnostics only: what
/// is accepted or refused is decided by the caller.
pub(crate) fn external_host_effect_dependency_error(
    cfg: &ProjectConfig,
    specs: &[&DiscoveredModuleSpec],
    inherits: bool,
) -> anyhow::Error {
    let mut roots = HostEffectRoots::default();
    let mut collateral = std::collections::BTreeSet::new();
    let git_err = crate::trusted_tools::git(&cfg.root_pkg.pkg_root).err();
    for spec in specs {
        let (name, pkg) = (spec.module_name.as_str(), spec.pkg_name.as_str());
        match host_effect_cause(cfg, spec, inherits) {
            None => {
                collateral.insert(name);
            }
            Some(HostEffectCause::Untrustable(why)) => roots.other.push((name, pkg, why)),
            Some(HostEffectCause::UntracedInclude) => roots.untraced.push((name, pkg, INCLUDE_WHY)),
            Some(HostEffectCause::Source(why)) => {
                let root = (name, pkg, why);
                if is_clean_pinned_external(cfg, spec) {
                    roots.trustable.push(root);
                } else if git_err.is_some()
                    && manifest_pinned_git_rev_for_pkg(
                        cfg,
                        &spec.pkg_name,
                        &spec.pkg_base_name,
                        &spec.pkg_root,
                    )
                    .is_some()
                {
                    roots.git_blocked.push(root);
                } else {
                    roots.other.push(root);
                }
            }
        }
    }
    for list in [&mut roots.trustable, &mut roots.git_blocked, &mut roots.other, &mut roots.untraced]
    {
        list.sort_unstable();
        list.dedup();
    }
    roots.collateral = collateral.len();
    let git_err = git_err.map(|e| format!("{e:#}"));
    anyhow::anyhow!("{}", render_host_effect_error(&roots, git_err.as_deref()))
}

/// Message of [`external_host_effect_dependency_error`]. Bounded whatever the project size: at
/// most [`MAX_LISTED_ROOT_CAUSES`] roots are spelled out and at most [`MAX_TRUST_SNIPPET_BYTES`]
/// of module names appear in the snippet (the truncation is stated).
pub(crate) fn render_host_effect_error(roots: &HostEffectRoots, git_err: Option<&str>) -> String {
    use std::fmt::Write as _;
    let HostEffectRoots { trustable, git_blocked, other, untraced, collateral } = roots;
    let n_roots = trustable.len() + git_blocked.len() + other.len() + untraced.len();
    // Without trusted git, dependencies are judged by the strict non-pinned rules, so the
    // root-cause split is not meaningful until git works.
    let git_first = git_err.filter(|_| !git_blocked.is_empty());
    let split = if git_first.is_some() {
        String::new()
    } else {
        format!(
            ": {n_roots} on their own account (host-state dependence, or modules no trust list can \
             admit) and {collateral} only because they import one of those"
        )
    };
    let mut msg = format!(
        "Refusing to trust stale external host-effect dependency module(s): {} dependency \
         module(s) are refused{split}. Lake's trace cannot observe host state (environment, \
         files), so their `.olean`s cannot be proven fresh, and turbo-lean never deletes \
         dependency-checkout artifacts.\n",
        n_roots + collateral,
    );
    if let Some(err) = git_first {
        let err = err.trim_start_matches("Trusted Git unavailable: ");
        let _ = write!(
            msg,
            "\nFIRST: trusted git is unavailable ({err}), so dependencies cannot be proven clean \
             git-pinned and `[host_effects] trust` cannot apply yet. Point `TURBO_LEAN_GIT` at a \
             git >= 2.46 outside any checkout, or upgrade git, then retry: the error then lists \
             the exact modules to trust. See docs/AGENT_ONBOARDING.md#git-requirement\n"
        );
    }
    // Roots no trust list can clear come first, so they are never hidden behind trustable ones.
    let listed: Vec<_> = other.iter().chain(untraced).chain(trustable).collect();
    let shown = listed.len().min(MAX_LISTED_ROOT_CAUSES);
    if shown > 0 {
        let _ = writeln!(msg, "\nRoot causes ({shown} of {} shown):", listed.len());
    }
    for (name, pkg, why) in &listed[..shown] {
        let _ = writeln!(msg, "  - `{name}` (package `{pkg}`): {why}");
    }
    let blocked = !(git_blocked.is_empty() && other.is_empty() && untraced.is_empty());
    if !trustable.is_empty() {
        let mut names = String::new();
        let mut named = 0;
        for (name, ..) in trustable {
            let line = format!("  {},\n", toml::Value::String((*name).to_string()));
            if names.len() + line.len() > MAX_TRUST_SNIPPET_BYTES {
                break;
            }
            names.push_str(&line);
            named += 1;
        }
        let cleared = if named == trustable.len() && !blocked {
            format!("It clears the {collateral} importers too.")
        } else {
            format!("The {collateral} importers are cleared only once every root cause is.")
        };
        let _ = write!(
            msg,
            "\n{} root cause(s) are in clean git-pinned dependencies. If you accept that they only \
             read host state inside elaborators that do not change the `.olean`, merge these names \
             into `trust` in the existing `[host_effects]` table of turbo-lean.toml, keeping its \
             current entries (a second `[host_effects]` table is a TOML error), or add this table \
             if there is none:\n\n[host_effects]\ntrust = [\n{names}]\n\nThis declares that \
             exactly these modules build host-independent `.olean`s (your audited claim, bound \
             into the kernel policy digest). {cleared} See docs/AGENT_ONBOARDING.md#trust-model\n",
            trustable.len(),
        );
        if named < trustable.len() {
            let _ = writeln!(
                msg,
                "Only the first {named} of {} names fit: merge them, re-run, and merge the next \
                 ones the same way.",
                trustable.len()
            );
        }
    }
    if !other.is_empty() {
        let _ = writeln!(
            msg,
            "\n{} root cause(s) cannot be trusted: `[host_effects] trust` covers only clean \
             git-pinned dependencies, not path or dirty checkouts, and no test or unreadable \
             module. Rebuild that package under the current host state, restore a clean checkout \
             of the pinned revision, or remove the host read.",
            other.len(),
        );
    }
    if !untraced.is_empty() {
        let _ = writeln!(
            msg,
            "\n{} root cause(s) embed files via `include_str` that no Lake input target covers. \
             This check never reads `[host_effects] trust`, so a trust entry would not clear them. \
             The library must declare the included file as a Lake input (`needs`), or the module \
             must not be imported (for a pinned dependency: use a revision that does).",
            untraced.len(),
        );
    }
    msg.truncate(msg.trim_end().len());
    msg
}

pub(crate) fn source_ineligible_for_stamp_reuse_from_analysis(
    cfg: &ProjectConfig,
    pkg_root: &Path,
    module_name: &str,
    src_path: &Path,
    analysis: &CachedSourceAnalysis,
) -> bool {
    // `[hygiene] test_modules`: a waived `run_cmd` may change the environment, so the module is
    // never reused from a stamp or cache.
    if analysis.hygiene.waived_as_test_module(module_name)
        || crate::splitter::hygiene_negative_control_module(module_name)
    {
        census_cause(module_name, "test_or_waiver");
        return true;
    }
    let Some(pkg_root_canon) = canonicalize_dir_cached(pkg_root) else {
        census_cause(module_name, "unknown_input");
        return true;
    };
    let clean_pinned = pkg_root_is_clean_git_pinned_dep(cfg, &pkg_root_canon);
    if clean_pinned && crate::splitter::host_effects_trusted(module_name) {
        return false;
    }
    // H-B11a' Mechanism B: a reviewed module at exactly its reviewed source digest.
    if clean_pinned && !cfg.is_untrusted && !host_effect_audits_disabled() && crate::splitter::audited_pinned_module(module_name, &analysis.blake3).is_some() {
        return false;
    }
    let base_reads_host = if clean_pinned {
        analysis.pinned_reads_host_state_non_audited
    } else {
        analysis.reads_host_state_non_audited
    };
    let invokes_untrusted_audit = analysis.invoked_audited_modules.iter().any(|m| {
        cfg.is_untrusted || !crate::splitter::host_effects_trusted(m)
    });
    if base_reads_host || invokes_untrusted_audit {
        census_cause(module_name, "host_read");
        return true;
    }
    if !analysis.uses_include_str {
        // When the source contains no `include_str` / `include_bytes`, `module_includes_all_covered_by_lake_inputs`
        // returns `true` whenever `pkg_root` matches a package in `cfg`.
        let in_cfg = std::iter::once(&cfg.root_pkg).chain(cfg.dep_pkgs.iter()).any(|pkg| canonicalize_dir_cached(&pkg.pkg_root).is_some_and(|r| r == pkg_root_canon));
        if !in_cfg { census_cause(module_name, "unknown_input"); }
        return !in_cfg;
    }
    // Rare path: file actually uses `include_str!` — read source text to verify lake input coverage.
    let Ok(src_raw) = fs::read_to_string(src_path) else {
        census_cause(module_name, "invalid_source");
        return true;
    };
    // Every decision below judges exactly the bytes the analysis describes (review B04-p2a).
    if *blake3::hash(src_raw.as_bytes()).as_bytes() != analysis.blake3 {
        census_cause(module_name, "invalid_source");
        return true;
    }
    let covered = std::iter::once(&cfg.root_pkg)
        .chain(cfg.dep_pkgs.iter())
        .find(|pkg| canonicalize_dir_cached(&pkg.pkg_root).is_some_and(|r| r == pkg_root_canon))
        .is_some_and(|pkg| {
            module_includes_all_covered_by_lake_inputs(pkg, module_name, src_path, &src_raw)
        });
    let embedded = covered || (clean_pinned && pinned_includes_embedded_in_lake_olean(cfg, &pkg_root_canon, module_name, src_path, &src_raw));
    if embedded { false } else { census_cause(module_name, "uncovered_include"); true }
}

/// H-B11a' Mechanism A (review B04-p2a): whether the single file a clean git-pinned dependency module
/// embeds with `include_str` is provably the content its Lake `.olean` was built with, although Lake's
/// trace does not record it. Exactly one site ([`crate::splitter::extract_include_str_paths_strict`]),
/// so two embedded files can never have swapped contents; its path is leading `..` components then
/// plain names, walked from the source directory (itself free of symlinks inside the package) one
/// component at a time: never a symlink, never under `.lake`, staying inside the package, ending at a
/// regular file whose canonical path is itself. Its bytes must equal the blob of that path in the
/// manifest-pinned revision (`git cat-file blob <rev>:<path>`: exact path, byte-for-byte); the module
/// source must not itself contain those bytes; the `.olean` (a regular file) must hold them as a
/// persistent Lean string object ([`olean_embeds_lean_string`]); and the file must be no newer than
/// the `.olean`. `false` (fail closed) otherwise, including when Mechanism A/B is disabled.
pub(crate) fn pinned_includes_embedded_in_lake_olean(
    cfg: &ProjectConfig,
    canon_pkg_root: &Path,
    module_name: &str,
    src_path: &Path,
    src_raw: &str,
) -> bool {
    if host_effect_audits_disabled() { return false; }
    let Some(rels) = crate::splitter::extract_include_str_paths_strict(src_raw) else { return false };
    let [rel] = rels.as_slice() else { return false };
    if !pkg_root_is_clean_git_pinned_dep(cfg, canon_pkg_root) { return false; }
    let Some(pkg) = cfg.dep_pkgs.iter().find(|p| canonicalize_dir_cached(&p.pkg_root).is_some_and(|r| r == canon_pkg_root)) else { return false };
    let Some(spec) = resolve_module_in_package(pkg, false, module_name) else { return false };
    let Some(rev) = manifest_pinned_git_rev_for_pkg(cfg, &spec.pkg_name, &spec.pkg_base_name, &spec.pkg_root) else { return false };
    let olean = spec_olean_path(&spec);
    let Ok(olean_meta) = fs::symlink_metadata(&olean) else { return false };
    let (true, Ok(olean_mtime), Ok(olean_bytes)) = (olean_meta.is_file(), olean_meta.modified(), fs::read(&olean)) else { return false };
    // The source directory, relative to the package, with no symlink on the way.
    let (Ok(src_canon), Ok(src_rel)) = (src_path.canonicalize(), src_path.strip_prefix(&pkg.pkg_root)) else { return false };
    if src_canon.strip_prefix(canon_pkg_root).ok() != Some(src_rel) { return false; }
    let Some(mut target) = src_canon.parent().map(Path::to_path_buf) else { return false };
    let mut seen_name = false;
    for c in rel.components() {
        match c {
            std::path::Component::ParentDir if !seen_name => {
                if !target.pop() || !target.starts_with(canon_pkg_root) { return false; }
            }
            std::path::Component::Normal(seg) => {
                seen_name = true;
                target.push(seg);
                match fs::symlink_metadata(&target) {
                    Ok(m) if !m.file_type().is_symlink() => {}
                    _ => return false,
                }
            }
            _ => return false,
        }
    }
    let Ok(rel_to_pkg) = target.strip_prefix(canon_pkg_root) else { return false };
    if rel_to_pkg.as_os_str().is_empty() || rel_to_pkg.components().next().is_some_and(|c| c.as_os_str() == ".lake") { return false; }
    let Ok(meta) = fs::symlink_metadata(&target) else { return false };
    let (true, Ok(mtime)) = (meta.is_file(), meta.modified()) else { return false };
    if fs::canonicalize(&target).ok().as_ref() != Some(&target) || mtime > olean_mtime { return false; }
    let Ok(content) = fs::read(&target) else { return false };
    // The module's own text may not produce those bytes: neither raw nor in any decoded string literal
    // (`"…\n…"` decodes to bytes its source does not contain verbatim).
    if src_raw.as_bytes().windows(content.len().max(1)).any(|w| w == content.as_slice()) { return false; }
    let Some(literals) = decoded_lean_string_literals(&crate::splitter::strip_lean_comments(src_raw)) else { return false };
    if literals.iter().any(|l| l.as_bytes().windows(content.len().max(1)).any(|w| w == content.as_slice())) { return false; }
    if !olean_embeds_lean_string(&olean_bytes, &content) { return false; }
    // Byte-for-byte the blob of that exact path at the pinned revision (no pathspec interpretation).
    let Some(rel_str) = rel_to_pkg.to_str().map(|s| s.replace('\\', "/")) else { return false };
    let Ok(mut git) = crate::trusted_tools::git(canon_pkg_root) else { return false };
    git.arg("-C").arg(canon_pkg_root).args(["cat-file", "blob"]).arg(format!("{rev}:{rel_str}"));
    git.output().is_ok_and(|o| o.status.success() && o.stdout == content)
}

/// Every `"…"` string literal of comment-free Lean source, decoded (`\\n`, `\\t`, `\\r`, `\\\\`, `\\"`,
/// `\\'`, `\\xHH`, `\\uHHHH`, `\\u{…}`; interpolation braces kept verbatim). `None` on any escape or
/// literal it cannot decode (fail closed). A `'"'` character literal is skipped.
pub(crate) fn decoded_lean_string_literals(code: &str) -> Option<Vec<String>> {
    let mut out = Vec::new();
    let mut chars = code.char_indices().peekable();
    while let Some((i, c)) = chars.next() {
        if c == '\'' && code[i..].starts_with("'\"'") {
            chars.next();
            chars.next();
            continue;
        }
        if c != '"' { continue; }
        let mut lit = String::new();
        loop {
            let (_, c) = chars.next()?;
            match c {
                '"' => break,
                '\\' => {
                    let (_, e) = chars.next()?;
                    match e {
                        'n' => lit.push('\n'), 't' => lit.push('\t'), 'r' => lit.push('\r'),
                        '\\' | '"' | '\'' | '{' | '}' => lit.push(e),
                        'x' => {
                            let h: String = (0..2).map(|_| chars.next().map(|(_, c)| c)).collect::<Option<_>>()?;
                            lit.push(char::from_u32(u32::from_str_radix(&h, 16).ok()?)?);
                        }
                        'u' => {
                            let h: String = if chars.peek().is_some_and(|(_, c)| *c == '{') {
                                chars.next();
                                let mut h = String::new();
                                loop { let (_, c) = chars.next()?; if c == '}' { break; } h.push(c); }
                                h
                            } else {
                                (0..4).map(|_| chars.next().map(|(_, c)| c)).collect::<Option<_>>()?
                            };
                            lit.push(char::from_u32(u32::from_str_radix(&h, 16).ok()?)?);
                        }
                        '\n' => { while chars.peek().is_some_and(|(_, c)| c.is_whitespace()) { chars.next(); } }
                        _ => return None,
                    }
                }
                c => lit.push(c),
            }
        }
        out.push(lit);
    }
    Some(out)
}

/// Whether `olean` holds `content` as a persistent Lean string object: header rc 0, `m_cs_sz` 1,
/// `m_other` 0, tag 249 at an 8-byte-aligned offset, then size = capacity = bytes + 1, UTF-8 length,
/// the bytes and NUL (the layout of 64-bit little-endian Lean 4.36 `.olean`s; other targets fail closed).
#[cfg(all(target_pointer_width = "64", target_endian = "little"))]
pub(crate) fn olean_embeds_lean_string(olean: &[u8], content: &[u8]) -> bool {
    let Ok(text) = std::str::from_utf8(content) else { return false };
    let size = (content.len() as u64 + 1).to_le_bytes();
    let mut needle = Vec::with_capacity(content.len() + 25);
    needle.extend_from_slice(&size);
    needle.extend_from_slice(&size);
    needle.extend_from_slice(&(text.chars().count() as u64).to_le_bytes());
    needle.extend_from_slice(content);
    needle.push(0);
    let mut from = 0;
    while let Some(i) = olean.get(from..).and_then(|h| h.windows(needle.len()).position(|w| w == needle.as_slice())) {
        let at = from + i;
        if at >= 8 && (at - 8) % 8 == 0 && olean[at - 8..at] == [0, 0, 0, 0, 1, 0, 0, 249] { return true; }
        from = at + 1;
    }
    false
}

#[cfg(not(all(target_pointer_width = "64", target_endian = "little")))]
pub(crate) fn olean_embeds_lean_string(_olean: &[u8], _content: &[u8]) -> bool { false }

thread_local! {
    static HOST_EFFECT_AUDITS_DISABLED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

fn host_effect_audits_disabled() -> bool { HOST_EFFECT_AUDITS_DISABLED.with(|c| c.get()) }

/// Whether reusing this clean pinned module's Lake `.olean` relies on Mechanism A or B (it is eligible,
/// but would not be without them). Such an `.olean` is reused locally only, never flattened into a
/// trusted publication (review B04-p2a item 6).
pub(crate) fn reuse_relies_on_host_effect_audits(cfg: &ProjectConfig, pkg_root: &Path, module_name: &str, src_path: &Path, src_raw: &str) -> bool {
    if source_ineligible_for_stamp_reuse(cfg, pkg_root, module_name, src_path, src_raw) { return false; }
    HOST_EFFECT_AUDITS_DISABLED.with(|c| c.set(true));
    let without = source_ineligible_for_stamp_reuse(cfg, pkg_root, module_name, src_path, src_raw);
    HOST_EFFECT_AUDITS_DISABLED.with(|c| c.set(false));
    without
}

pub(crate) fn source_ineligible_for_stamp_reuse(
    cfg: &ProjectConfig,
    pkg_root: &Path,
    module_name: &str,
    src_path: &Path,
    src_raw: &str,
) -> bool {
    if waived_or_negative_control_module(module_name, src_raw) {
        return true;
    }
    let Some(pkg_root) = canonicalize_dir_cached(pkg_root) else {
        return true;
    };
    let clean_pinned = pkg_root_is_clean_git_pinned_dep(cfg, &pkg_root);
    // `[host_effects] trust`: the project vouches that this module of a clean git-pinned
    // dependency builds an `.olean` independent of host state (e.g. its host reads run only in
    // elaborators that emit messages). The pin fixes its source; the trust list is part of the
    // kernel policy digest, so verdicts reached under it are never reused without it.
    if clean_pinned && crate::splitter::host_effects_trusted(module_name) {
        return false;
    }
    // H-B11a' Mechanism B: the same reviewed-digest rule as the cached path.
    if clean_pinned && !cfg.is_untrusted && !host_effect_audits_disabled() && crate::splitter::audited_pinned_module(module_name, blake3::hash(src_raw.as_bytes()).as_bytes()).is_some() {
        return false;
    }
    let base_reads_host = if clean_pinned {
        crate::splitter::pinned_dep_source_may_read_host_state_excluding_audited(src_raw)
    } else {
        crate::splitter::source_may_read_host_state_excluding_audited(src_raw)
    };
    let invokes_untrusted_audit = crate::splitter::invoked_audited_syntax_modules(src_raw)
        .iter()
        .any(|m| cfg.is_untrusted || !crate::splitter::host_effects_trusted(m));
    let reads_host = base_reads_host || invokes_untrusted_audit;
    reads_host
        || !(std::iter::once(&cfg.root_pkg)
            .chain(cfg.dep_pkgs.iter())
            .find(|pkg| canonicalize_dir_cached(&pkg.pkg_root).is_some_and(|root| root == pkg_root))
            .is_some_and(|pkg| {
                module_includes_all_covered_by_lake_inputs(pkg, module_name, src_path, src_raw)
            })
            || (clean_pinned && pinned_includes_embedded_in_lake_olean(cfg, &pkg_root, module_name, src_path, src_raw)))
}

/// `canon_pkg_root` (already canonical) is a non-root dependency whose checkout is a clean Git
/// checkout of the exact revision pinned in `lake-manifest.json`. Fails closed (`false`).
pub(crate) fn pkg_root_is_clean_git_pinned_dep(cfg: &ProjectConfig, canon_pkg_root: &Path) -> bool {
    if canonicalize_dir_cached(&cfg.root_pkg.pkg_root).is_some_and(|r| r == canon_pkg_root) {
        return false;
    }
    let Some(pkg) = cfg
        .dep_pkgs
        .iter()
        .find(|p| canonicalize_dir_cached(&p.pkg_root).is_some_and(|r| r == canon_pkg_root))
    else {
        return false;
    };
    is_clean_git_pinned_pkg(cfg, false, &pkg.name, &pkg.base_name, canon_pkg_root)
}

/// True iff `path` lies inside the root project's own tree and outside every dependency package
/// checkout (e.g. `.lake/packages/*`). Only such artifacts may be deleted or reseeded by turbo-lean;
/// external package `.olean`s belong to their (git-pinned) checkouts and are never touched.
/// Fails closed (`false`) when either path cannot be canonicalized.
pub(crate) fn path_in_project(root: &Path, path: &Path) -> bool {
    let Some(canon_root) = canonicalize_dir_cached(root) else {
        return false;
    };
    // The path may not exist yet (e.g. a build dir); canonicalize its nearest existing ancestor.
    let mut existing = path;
    let mut suffix = Vec::new();
    let canon_path = loop {
        if let Some(c) = canonicalize_dir_cached(existing) {
            break suffix.iter().rev().fold(c, |acc: PathBuf, s| acc.join(s));
        }
        match fs::canonicalize(existing) {
            Ok(c) => break suffix.iter().rev().fold(c, |acc: PathBuf, s| acc.join(s)),
            Err(_) => match (existing.parent(), existing.file_name()) {
                (Some(parent), Some(name)) => {
                    if name == ".." {
                        return false;
                    }
                    suffix.push(name.to_os_string());
                    existing = parent;
                }
                _ => return false,
            },
        }
    };
    if !canon_path.starts_with(&canon_root) {
        return false;
    }
    let rel = canon_path.strip_prefix(&canon_root).unwrap_or(Path::new(""));
    !rel.starts_with(".lake/packages")
}

/// [`path_in_project`] for a module spec: the spec's package root must be the root project itself
/// (not a dependency checkout nested under it).
pub(crate) fn spec_in_project(cfg: &ProjectConfig, spec: &DiscoveredModuleSpec) -> bool {
    let root = &cfg.root_pkg.pkg_root;
    path_in_project(root, &spec.pkg_root)
        && path_in_project(root, &spec.build_lib_lean_dir)
        && !cfg.dep_pkgs.iter().any(|dp| {
            canonicalize_dir_cached(&dp.pkg_root)
                .zip(canonicalize_dir_cached(&spec.pkg_root))
                .is_some_and(|(d, s)| d == s)
        })
}

/// Whether a root-package module's runtime replacements (`@[extern]`, pure-escape `IO`,
/// unallowlisted `@[implemented_by]` / `@[csimp]`) keep it out of the module cache.
///
/// `@[extern]` alone is admitted when the project opts in with `[ffi] cache_sources` and:
/// - every `@[extern "<sym>"]` in the module is allowlisted for it in `[ffi] allow`, with no
///   `attribute [extern]` command and no `unsafeIO` / `unsafeBaseIO` / `unsafePerformIO`;
/// - the root package does not precompile modules, so Lean never loads the shim while it
///   elaborates and the `.olean` / `.ilean` / `.c` cannot depend on native code;
/// - the configured shim sources and Lake config resolve, and their digest is bound into every
///   root-package module key (`compute_module_cas_key_pair_with_dynlibs_and_csimp`).
///
/// Trust domains are unchanged: an untrusted run may read actions a trusted producer stored
/// under the same key, but only stores its own under `untrusted`.
pub(super) fn root_runtime_replacement_disallowed(
    cfg: &ProjectConfig,
    pkg_root: &Path,
    module_name: &str,
    flags: crate::splitter::RawRootRuntimeReplacementFlags,
    src: impl FnOnce() -> Option<String>,
) -> bool {
    if !flags.is_disallowed_under_current_env() {
        return false;
    }
    let without_extern = crate::splitter::RawRootRuntimeReplacementFlags {
        has_extern_or_unsafe_io: false,
        ..flags
    };
    if without_extern.is_disallowed_under_current_env()
        || pkg_extern_libs_reach_elaboration(&cfg.root_pkg)
    {
        return true;
    }
    !(src().is_some_and(|s| crate::splitter::root_source_externs_all_allowlisted(module_name, &s))
        && crate::splitter::ffi_cache_sources_digest(pkg_root).is_some())
}

/// Whether `[host_effects] trust_pure_elab` leaves a path-dependency module refused. Both
/// predicates below combine it with their ordinary rules by `&&`, so the attestation can only
/// admit a module the ordinary rules refuse, never refuse one they admit, and it means the same on
/// the cached-analysis and source-text paths.
///
/// Root modules do not consult it: the defense-in-depth check refuses everything
/// `root_runtime_replacement_disallowed` refuses, so it could never admit one more.
///
/// The attestation admits only in a trusted run, for a module its configured patterns cover, when
/// the source (`src`) passes the mandatory defense-in-depth check. An unreadable source refuses.
fn pure_elab_trust_refuses(
    cfg: &ProjectConfig,
    module_name: &str,
    src: impl FnOnce() -> Option<String>,
) -> bool {
    cfg.is_untrusted
        || !crate::splitter::pure_elab_trusted(module_name)
        || src().is_none_or(|s| {
            crate::splitter::source_violates_pure_elab_defense_in_depth(
                &s,
                crate::splitter::has_nonempty_policy_env("TURBO_LEAN_ALLOWED_CSIMP"),
                crate::splitter::has_nonempty_policy_env("TURBO_LEAN_ALLOWED_IMPLEMENTED_BY"),
            )
        })
}

pub(super) fn source_has_disallowed_elab_host_effects_from_analysis(
    cfg: &ProjectConfig, pkg_root: &Path, is_root_pkg: bool, is_git_pinned: bool,
    module_name: &str, src_path: &Path, analysis: &CachedSourceAnalysis,
) -> bool {
    let refused = source_has_disallowed_elab_host_effects_from_analysis_inner(cfg, pkg_root, is_root_pkg, is_git_pinned, module_name, src_path, analysis);
    // W1.5-WARM-A: on refusal, retain all direct causes derivable from the frozen analysis.
    if census_enabled() && refused { census_note_analysis_causes(module_name, analysis, is_git_pinned, cfg.is_untrusted); }
    refused
}

/// Body of [`source_has_disallowed_elab_host_effects_from_analysis`]; the census attribution wraps it.
fn source_has_disallowed_elab_host_effects_from_analysis_inner(
    cfg: &ProjectConfig, pkg_root: &Path, is_root_pkg: bool, is_git_pinned: bool,
    module_name: &str, src_path: &Path, analysis: &CachedSourceAnalysis,
) -> bool {
    // `[hygiene] test_modules`: a waived `run_cmd` may change the environment, so the module and
    // its importers are built but never cached.
    if analysis.hygiene.waived_as_test_module(module_name)
        || crate::splitter::hygiene_negative_control_module(module_name)
    {
        return true;
    }
    // Source text read back to refine the analysis: exactly the bytes `analysis` describes, so a
    // file rewritten after it was analysed fails closed instead of being judged on other text.
    let analysed_src = || {
        fs::read(src_path)
            .ok()
            .filter(|raw| *blake3::hash(raw).as_bytes() == analysis.blake3)
            .and_then(|raw| String::from_utf8(raw).ok())
    };
    if source_ineligible_for_stamp_reuse_from_analysis(
        cfg,
        pkg_root,
        module_name,
        src_path,
        analysis,
    ) {
        true
    } else if is_root_pkg {
        root_runtime_replacement_disallowed(
            cfg,
            pkg_root,
            module_name,
            analysis.root_runtime_flags,
            analysed_src,
        )
    } else if is_git_pinned {
        false
    } else {
        let allowed_ffi_only = || {
            !cfg.is_untrusted
                && crate::splitter::module_has_allowed_ffi(module_name)
                && analysed_src().is_some_and(|src_raw| {
                    !crate::splitter::source_may_execute_elab_host_effects_allowing_allowlisted_ffi(
                        module_name,
                        &src_raw,
                    )
                })
        };
        analysis.elab_host_effects_allow_pure_macros
            && !allowed_ffi_only()
            && pure_elab_trust_refuses(cfg, module_name, analysed_src)
    }
}

pub(crate) fn spec_source_has_disallowed_elab_host_effects_from_analysis(
    cfg: &ProjectConfig,
    spec: &DiscoveredModuleSpec,
    analysis: &CachedSourceAnalysis,
) -> bool {
    source_has_disallowed_elab_host_effects_from_analysis(
        cfg,
        &spec.pkg_root,
        spec.is_root_pkg,
        !spec.is_root_pkg && is_git_pinned_manifest_package(cfg, spec),
        &spec.module_name,
        &spec.src_path,
        analysis,
    )
}

pub(super) fn node_source_has_disallowed_elab_host_effects_from_analysis(
    cfg: &ProjectConfig,
    node: &ModuleNode,
    analysis: &CachedSourceAnalysis,
) -> bool {
    source_has_disallowed_elab_host_effects_from_analysis(
        cfg,
        &node.pkg_root,
        node.is_root_pkg,
        !node.is_root_pkg && node_is_git_pinned_manifest_package(cfg, node),
        &node.module_name,
        &node.src_path,
        analysis,
    )
}

pub(super) fn source_has_disallowed_elab_host_effects_for_module(
    cfg: &ProjectConfig,
    pkg_root: &Path,
    is_root_pkg: bool,
    is_git_pinned: bool,
    module_name: &str,
    src_path: &Path,
    src_raw: &str,
) -> bool {
    if waived_or_negative_control_module(module_name, src_raw) {
        true
    } else if source_ineligible_for_stamp_reuse(cfg, pkg_root, module_name, src_path, src_raw) {
        true
    } else if is_root_pkg {
        root_runtime_replacement_disallowed(
            cfg,
            pkg_root,
            module_name,
            crate::splitter::scan_raw_root_runtime_replacement_flags(src_raw),
            || Some(src_raw.to_string()),
        )
    } else if is_git_pinned {
        false
    } else {
        let allowed_ffi_only = || {
            !cfg.is_untrusted
                && crate::splitter::module_has_allowed_ffi(module_name)
                && !crate::splitter::source_may_execute_elab_host_effects_allowing_allowlisted_ffi(
                    module_name,
                    src_raw,
                )
        };
        crate::splitter::source_may_execute_elab_host_effects(src_raw, false)
            && !allowed_ffi_only()
            && pure_elab_trust_refuses(cfg, module_name, || Some(src_raw.to_string()))
    }
}

pub(crate) fn spec_source_has_disallowed_elab_host_effects(
    cfg: &ProjectConfig,
    spec: &DiscoveredModuleSpec,
    src_raw: &str,
) -> bool {
    source_has_disallowed_elab_host_effects_for_module(
        cfg,
        &spec.pkg_root,
        spec.is_root_pkg,
        !spec.is_root_pkg && is_git_pinned_manifest_package(cfg, spec),
        &spec.module_name,
        &spec.src_path,
        src_raw,
    )
}

/// The directories of `lean_path`, then `toolchain_lib` when set and not among them: where the
/// replay walks (and the #791 prefetch) resolve imported `.olean`s.
pub(crate) fn olean_search_dirs(lean_path: &str, toolchain_lib: &Path) -> Vec<PathBuf> {
    let mut dirs: Vec<PathBuf> = std::env::split_paths(lean_path).collect();
    if !toolchain_lib.as_os_str().is_empty() && !dirs.iter().any(|d| d == toolchain_lib) {
        dirs.push(toolchain_lib.to_path_buf());
    }
    dirs
}

pub(crate) fn try_build_lean_search_path(
    cfg: &ProjectConfig,
    is_untrusted: bool,
) -> Result<(String, String)> {
    let mut lp_parts = Vec::new();
    let mut ld_parts = Vec::new();
    let push_unique = |vec: &mut Vec<String>, s: String| {
        if !s.is_empty() && !vec.contains(&s) {
            vec.push(s);
        }
    };
    let root_build = cfg.root_pkg.build_root();
    let root_lib_lean = root_build.join(&cfg.root_pkg.lean_lib_dir);
    let root_native_lib = root_build.join(&cfg.root_pkg.native_lib_dir);
    let root_lib = root_build.join("lib");
    let root_lp = path_to_utf8_lean_path_entry(&root_lib_lean)?;
    push_unique(&mut lp_parts, root_lp.clone());
    push_unique(&mut ld_parts, root_native_lib.to_string_lossy().to_string());
    push_unique(&mut ld_parts, root_lib.to_string_lossy().to_string());
    push_unique(&mut ld_parts, root_lp);
    for dp in &cfg.dep_pkgs {
        let dep_build = dp.build_root();
        let dep_lib_lean = dep_build.join(&dp.lean_lib_dir);
        let dep_native_lib = dep_build.join(&dp.native_lib_dir);
        let dep_lib = dep_build.join("lib");
        let dep_lp = path_to_utf8_lean_path_entry(&dep_lib_lean)?;
        push_unique(&mut lp_parts, dep_lp.clone());
        push_unique(&mut ld_parts, dep_native_lib.to_string_lossy().to_string());
        push_unique(&mut ld_parts, dep_lib.to_string_lossy().to_string());
        push_unique(&mut ld_parts, dep_lp);
    }
    if !is_untrusted {
        if let Some(caller_lp) = caller_lean_path_utf8()? {
            for dir in split_lean_path_entries(std::ffi::OsStr::new(&caller_lp)) {
                let anchored = anchor_lean_path_entry(dir)?;
                push_unique(&mut lp_parts, path_to_utf8_lean_path_entry(&anchored)?);
            }
        }
    }
    let tc_lp = path_to_utf8_lean_path_entry(&cfg.toolchain_lib_lean)?;
    if !lp_parts.contains(&tc_lp) {
        lp_parts.push(tc_lp.clone());
    }
    ld_parts.push(tc_lp);
    ld_parts.push(cfg.toolchain_lib.to_string_lossy().to_string());
    if !is_untrusted {
        if let Ok(orig_ld) = std::env::var("LD_LIBRARY_PATH") {
            if !orig_ld.trim().is_empty() {
                ld_parts.push(orig_ld);
            }
        }
    }
    Ok((lp_parts.join(":"), ld_parts.join(":")))
}

pub(crate) fn build_lean_search_path(cfg: &ProjectConfig, is_untrusted: bool) -> (String, String) {
    try_build_lean_search_path(cfg, is_untrusted)
        .unwrap_or_else(|_| (INVALID_LEAN_PATH_SENTINEL.to_string(), String::new()))
}
pub(crate) fn scrub_untrusted_env(cmd: &mut Command) {
    for (k, _) in std::env::vars() {
        let ku = k.to_ascii_uppercase();
        if ku.contains("TOKEN")
            || ku.contains("SECRET")
            || ku.contains("KEY")
            || ku.contains("PASSWORD")
            || ku.contains("CREDENTIAL")
            || ku.starts_with("AWS_")
            || ku.starts_with("GH_")
            || ku.starts_with("GITHUB_")
            || ku.starts_with("GIT_")
            || ku.starts_with("OPENAI_")
            || ku.starts_with("ANTHROPIC_")
            || ku == "LEAN_SRC_PATH"
            || ku == "LAKE"
            || ku == "LAKE_HOME"
            || ku == "LD_PRELOAD"
            || ku == "LD_AUDIT"
            || ku == "DYLD_INSERT_LIBRARIES"
        {
            cmd.env_remove(&k);
        }
    }
}
pub(super) struct TempDirGuard(pub(super) PathBuf);
impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Typed timeout marker for `run_command_with_timeout*` so call sites can attribute a
/// timeout to the right knob by downcast instead of string matching.
#[derive(Debug, Clone, Copy)]
pub(crate) struct CommandTimedOut {
    pub(crate) timeout: std::time::Duration,
}

impl std::fmt::Display for CommandTimedOut {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "`lean` command timed out after {}ms",
            self.timeout.as_millis()
        )
    }
}

impl std::error::Error for CommandTimedOut {}

/// Context attached to a [`CommandTimedOut`] from a single module's `lean` compile, naming the
/// module and the `TURBO_LEAN_MODULE_TIMEOUT_SECS` budget. The typed timeout stays the root cause
/// (downcastable), and the error is never relabelled as a failure to invoke `lean`.
#[derive(Debug, Clone)]
pub(crate) struct ModuleCompileTimedOut {
    pub(crate) module: String,
    pub(crate) module_timeout_secs: u64,
}

impl std::fmt::Display for ModuleCompileTimedOut {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "Native Lean compilation of module `{}` timed out (module_timeout_secs={}, set TURBO_LEAN_MODULE_TIMEOUT_SECS to raise it)",
            self.module, self.module_timeout_secs
        )
    }
}

/// Label an error from running one module's `lean` compile: a timeout keeps its typed
/// [`CommandTimedOut`] cause and gets a [`ModuleCompileTimedOut`] context; only an actual
/// spawn/exec failure is reported as a failure to invoke the compiler.
pub(crate) fn label_module_compile_run_err(
    err: anyhow::Error,
    lean_bin: &Path,
    module: &str,
    module_timeout_secs: u64,
) -> anyhow::Error {
    if err.downcast_ref::<CommandTimedOut>().is_some() {
        return err.context(ModuleCompileTimedOut {
            module: module.to_string(),
            module_timeout_secs,
        });
    }
    err.context(format!(
        "Failed to invoke `lean` compiler ({}) for module `{}`",
        lean_bin.display(),
        module
    ))
}

pub(crate) fn run_command_with_timeout(
    cmd: &mut Command,
    timeout: std::time::Duration,
    is_untrusted: bool,
) -> Result<std::process::Output> {
    run_command_with_timeout_pinned_fd(cmd, timeout, is_untrusted, None)
}

pub(crate) fn run_command_with_timeout_pinned_fd(
    cmd: &mut Command,
    timeout: std::time::Duration,
    is_untrusted: bool,
    pinned_dir_raw_fd: Option<i32>,
) -> Result<std::process::Output> {
    struct InvalidateGitMemoOnDrop;
    impl Drop for InvalidateGitMemoOnDrop {
        fn drop(&mut self) {
            crate::trusted_tools::invalidate_git_filter_memo();
        }
    }
    let _invalidate_git_memo = InvalidateGitMemoOnDrop;
    #[cfg(target_os = "linux")]
    let _inherited_dir_fd: Option<std::os::unix::io::OwnedFd> = if !is_untrusted {
        if let Some(src_fd) = pinned_dir_raw_fd {
            use std::os::unix::io::FromRawFd;
            let dup_fd = unsafe { libc::fcntl(src_fd, libc::F_DUPFD_CLOEXEC, 32) };
            anyhow::ensure!(
                dup_fd >= 0,
                "Failed to duplicate pinned closure snapshot dir_fd {}: {}",
                src_fd,
                std::io::Error::last_os_error()
            );
            let owned = unsafe { std::os::unix::io::OwnedFd::from_raw_fd(dup_fd) };
            let cur_lp = cmd
                .get_envs()
                .find(|(k, _)| *k == std::ffi::OsStr::new("LEAN_PATH"))
                .and_then(|(_, v)| v.map(|s| s.to_string_lossy().to_string()))
                .unwrap_or_default();
            let new_lp = match cur_lp.split_once(':') {
                Some((_, rest)) if !rest.is_empty() => format!("/proc/self/fd/{dup_fd}:{rest}"),
                _ => format!("/proc/self/fd/{dup_fd}"),
            };
            cmd.env("LEAN_PATH", new_lp);
            Some(owned)
        } else {
            None
        }
    } else {
        None
    };
    #[cfg(not(target_os = "linux"))]
    let _ = pinned_dir_raw_fd;
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        cmd.process_group(0);
        #[cfg(target_os = "linux")]
        let child_keep_fd: Option<i32> = {
            use std::os::unix::io::AsRawFd;
            _inherited_dir_fd.as_ref().map(|f| f.as_raw_fd())
        };
        #[cfg(not(target_os = "linux"))]
        let child_keep_fd: Option<i32> = None;
        if is_untrusted || child_keep_fd.is_some() {
            unsafe {
                cmd.pre_exec(move || {
                    if let Some(fd) = child_keep_fd {
                        let flags = libc::fcntl(fd, libc::F_GETFD);
                        if flags < 0
                            || libc::fcntl(fd, libc::F_SETFD, flags & !libc::FD_CLOEXEC) < 0
                        {
                            return Err(std::io::Error::last_os_error());
                        }
                    }
                    if is_untrusted {
                        for (res, lim) in [
                            (libc::RLIMIT_CORE, 0),
                            (libc::RLIMIT_DATA, 12 * 1024 * 1024 * 1024),
                            (libc::RLIMIT_FSIZE, 512 * 1024 * 1024),
                        ] {
                            let mut cur = std::mem::zeroed::<libc::rlimit>();
                            let capped = if libc::getrlimit(res, &mut cur) == 0
                                && cur.rlim_max != libc::RLIM_INFINITY
                                && cur.rlim_max < lim
                            {
                                cur.rlim_max
                            } else {
                                lim
                            };
                            let r = libc::rlimit {
                                rlim_cur: capped,
                                rlim_max: capped,
                            };
                            if libc::setrlimit(res, &r) != 0 {
                                return Err(std::io::Error::last_os_error());
                            }
                        }
                    }
                    Ok(())
                });
            }
        }
    }
    cmd.stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped());
    // W2-RSS: begin a fresh per-child peak-RSS sampling window for this command (internally
    // kill-switched; a no-op without extra syscalls when `TURBO_LEAN_RSS_SCHED=0`).
    crate::shm_cache::reset_last_child_peak_rss_kib();
    let mut child = cmd.spawn()?;
    #[cfg(target_os = "linux")]
    drop(_inherited_dir_fd);
    let mut stdout_pipe = child.stdout.take();
    let mut stderr_pipe = child.stderr.take();
    let out_handle = std::thread::spawn(move || -> Vec<u8> {
        let mut buf = Vec::new();
        if let Some(ref mut r) = stdout_pipe {
            let _ = std::io::Read::read_to_end(r, &mut buf);
        }
        buf
    });
    let err_handle = std::thread::spawn(move || -> Vec<u8> {
        let mut buf = Vec::new();
        if let Some(ref mut r) = stderr_pipe {
            let _ = std::io::Read::read_to_end(r, &mut buf);
        }
        buf
    });
    let start = Instant::now();
    let mut poll_iter = 0u32;
    loop {
        // W2-RSS: fold a live RSS sample into this thread's per-child peak window (the call
        // site gate keeps `TURBO_LEAN_RSS_SCHED=0` at zero /proc reads).
        if crate::shm_cache::rss_sched_enabled() { crate::shm_cache::note_child_rss_sample_kib(child.id()); }
        if let Some(status) = child.try_wait()? {
            if !status.success() {
                crate::shm_cache::record_child_exit_status(status);
            }
            #[cfg(unix)]
            {
                let pgid = child.id() as i32;
                if pgid > 0 {
                    unsafe {
                        let _ = libc::kill(-pgid, libc::SIGKILL);
                    }
                }
            }
            let stdout = out_handle.join().unwrap_or_default();
            let stderr = err_handle.join().unwrap_or_default();
            return Ok(std::process::Output {
                status,
                stdout,
                stderr,
            });
        }
        if start.elapsed() >= timeout {
            #[cfg(unix)]
            {
                let pgid = child.id() as i32;
                if pgid > 0 {
                    unsafe {
                        let _ = libc::kill(-pgid, libc::SIGKILL);
                    }
                }
            }
            let _ = child.kill();
            let _ = child.wait();
            let _ = out_handle.join();
            let _ = err_handle.join();
            return Err(anyhow::Error::new(CommandTimedOut { timeout }));
        }
        let sleep_dur = if poll_iter < 25 {
            std::time::Duration::from_micros(200)
        } else if poll_iter < 50 {
            std::time::Duration::from_millis(1)
        } else {
            std::time::Duration::from_millis(5)
        };
        poll_iter = poll_iter.saturating_add(1);
        std::thread::sleep(sleep_dur);
    }
}

#[cfg(test)]
pub(super) static TEST_BWRAP_BIN_OVERRIDE: std::sync::Mutex<Option<String>> = std::sync::Mutex::new(None);

#[cfg(test)]
pub(crate) struct ScopedTestBwrapOverride {
    pub(super) prev: Option<String>,
}

#[cfg(test)]
impl ScopedTestBwrapOverride {
    pub(crate) fn set(val: impl Into<String>) -> Self {
        let mut guard = TEST_BWRAP_BIN_OVERRIDE
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let prev = guard.replace(val.into());
        Self { prev }
    }

    pub(crate) fn write_fake_bwrap_script(dir: &Path) -> std::io::Result<PathBuf> {
        let path = dir.join("fake_bwrap.sh");
        fs::write(
            &path,
            concat!(
                "#!/usr/bin/env bash\nset -euo pipefail\nENV_ARGS=()\nCHDIR=\"\"\n",
                "while [[ $# -gt 0 ]]; do\n  case \"$1\" in\n",
                "    --unshare-all|--new-session|--die-with-parent) shift ;;\n",
                "    --clearenv) ENV_ARGS=(\"-i\"); shift ;;\n",
                "    --setenv) ENV_ARGS+=(\"$2=$3\"); shift 3 ;;\n",
                "    --dev|--proc|--tmpfs) shift 2 ;;\n",
                "    --ro-bind|--ro-bind-try|--bind) shift 3 ;;\n",
                "    --chdir) CHDIR=\"$2\"; shift 2 ;;\n",
                "    *) break ;;\n  esac\ndone\n",
                "[[ -n \"$CHDIR\" ]] && cd \"$CHDIR\"\nexec env \"${ENV_ARGS[@]}\" \"$@\"\n",
            ),
        )?;
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let mut perms = fs::metadata(&path)?.permissions();
            perms.set_mode(0o755);
            fs::set_permissions(&path, perms)?;
        }
        Ok(path)
    }
}

#[cfg(test)]
impl Drop for ScopedTestBwrapOverride {
    fn drop(&mut self) {
        let prev = self.prev.take();
        let mut guard = TEST_BWRAP_BIN_OVERRIDE
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        *guard = prev;
    }
}

pub(crate) fn is_test_bwrap_override_active() -> bool {
    #[cfg(test)]
    if TEST_BWRAP_BIN_OVERRIDE
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .is_some()
    {
        return true;
    }
    std::env::var_os("TURBO_LEAN_TEST_BWRAP_BIN").is_some()
}

pub(crate) fn probe_bwrap_sandbox(project: &Path) -> Option<PathBuf> {
    #[cfg(test)]
    if let Some(test_bwrap) = TEST_BWRAP_BIN_OVERRIDE
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .clone()
        .or_else(|| std::env::var("TURBO_LEAN_TEST_BWRAP_BIN").ok())
    {
        let trimmed = test_bwrap.trim();
        if trimmed == "__NONE__" || trimmed.is_empty() {
            return None;
        }
        let p = PathBuf::from(trimmed);
        if p.is_file() {
            return Some(p);
        }
        return None;
    }
    let mut cands = Vec::new();
    if let Some(nix_bw) = option_env!("TURBO_LEAN_NIX_BWRAP").filter(|s| !s.is_empty()) {
        cands.push(nix_bw);
    }
    cands.extend([
        "/usr/bin/bwrap",
        "/bin/bwrap",
        "/run/current-system/sw/bin/bwrap",
    ]);
    probe_bwrap_candidates(project, &cands)
}

pub(super) fn probe_bwrap_candidates(project: &Path, candidates: &[&str]) -> Option<PathBuf> {
    let sys_path = crate::trusted_tools::trusted_sys_path();
    for candidate in candidates {
        let Ok(cand) = crate::trusted_tools::system_executable(Path::new(candidate), project)
        else {
            continue;
        };
        let mut probe = Command::new(&cand);
        probe.env_clear().env("PATH", &sys_path);
        probe.args([
            "--unshare-all",
            "--new-session",
            "--die-with-parent",
            "--clearenv",
            "--setenv",
            "PATH",
            &sys_path,
            "--dev",
            "/dev",
            "--proc",
            "/proc",
            "--tmpfs",
            "/tmp",
        ]);
        for sys_dir in [
            "/usr",
            "/bin",
            "/lib",
            "/lib64",
            "/etc",
            "/nix",
            "/run/current-system/sw",
        ] {
            let p = Path::new(sys_dir);
            if p.exists() {
                probe.arg("--ro-bind").arg(p).arg(p);
            }
        }
        let probe_bin = [
            "/usr/bin/true",
            "/bin/true",
            "/run/current-system/sw/bin/true",
        ]
        .into_iter()
        .find(|p| Path::new(p).exists())
        .unwrap_or("/bin/sh");
        if probe_bin == "/bin/sh" {
            probe.args(["/bin/sh", "-c", "true"]);
        } else {
            probe.arg(probe_bin);
        }
        if probe.output().map(|o| o.status.success()).unwrap_or(false) {
            return Some(cand);
        }
    }
    None
}

// ---- W1.5-WARM-A: opt-in module refusal census (`TURBO_LEAN_REFUSAL_CENSUS=1`). Diagnostics
// only: every helper below is a read-only side channel; when the variable is unset (or not
// exactly "1") nothing is recorded, nothing is emitted, and no decision, key or output changes.

pub(crate) type CensusRecord = serde_json::Map<String, serde_json::Value>;

/// Locked primary precedence: the first applicable code wins (hard > dep_hard > policy >
/// dep_policy > miss > hit).
pub(crate) const CENSUS_PRECEDENCE: [&str; 20] = [
    "invalid_source", "test_or_waiver", "host_read", "uncovered_include", "elab_effect",
    "extern_or_unsafe_io", "unknown_input", "dep_hard", "policy_csimp", "policy_implemented_by",
    "dep_policy", "key_changed", "no_action", "wrong_domain", "incomplete", "missing_blob",
    "corrupt_blob", "artifact_mismatch", "posture_mismatch", "hit",
];

#[derive(Default)]
pub(crate) struct CensusState {
    pub(crate) run: String, pub(crate) records: BTreeMap<String, CensusRecord>,
    pub(crate) ready: HashMap<String, Instant>, pub(crate) done: HashMap<String, Instant>,
    pub(crate) summary: Option<CensusRecord>, pub(crate) whole_build_hit: bool,
    pub(crate) last_flush: Option<Vec<CensusRecord>>, pub(crate) last_summary: Option<CensusRecord>,
}

static CENSUS: OnceLock<Mutex<CensusState>> = OnceLock::new();

pub(crate) fn census_enabled() -> bool { std::env::var("TURBO_LEAN_REFUSAL_CENSUS").as_deref() == Ok("1") }

pub(crate) fn census_primary<'a>(causes: &[&'a str]) -> &'a str {
    CENSUS_PRECEDENCE.iter().find(|p| causes.contains(p)).copied().unwrap_or("hit")
}

pub(crate) fn census_state() -> std::sync::MutexGuard<'static, CensusState> {
    CENSUS.get_or_init(|| Mutex::new(CensusState::default())).lock().unwrap_or_else(|e| e.into_inner())
}

/// Start a fresh census run id (called by the build driver and again by the native scheduler).
pub(crate) fn census_begin_run() -> Option<String> {
    if !census_enabled() { return None; }
    let mut st = census_state();
    let run = format!("run-{}-{}", std::process::id(), crate::db::now_unix());
    *st = CensusState { run: run.clone(), ..CensusState::default() };
    Some(run)
}

/// Merge `fields` into a module's record. A `key` merge stamps ready-time (ready-queue lookup)
/// and an `outcome` merge stamps terminal-time; `elapsed_us` = terminal − ready at flush.
pub(crate) fn census_update(module: &str, fields: serde_json::Value) {
    if !census_enabled() { return; }
    let Some(fields) = fields.as_object().cloned() else { return; };
    let mut st = census_state();
    let name = module.to_string();
    let (is_lookup, is_terminal) = (fields.contains_key("key"), fields.contains_key("outcome"));
    for (k, v) in fields { st.records.entry(name.clone()).or_default().insert(k, v); }
    if is_lookup { st.ready.entry(name.clone()).or_insert_with(Instant::now); }
    if is_terminal { st.done.entry(name).or_insert_with(Instant::now); }
}

/// Accumulate one applicable reason code (dedup); finalized into sorted `causes` + `primary`.
pub(crate) fn census_cause(module: &str, code: &'static str) {
    if !census_enabled() { return; }
    let mut st = census_state();
    let causes = st.records.entry(module.to_string()).or_default().entry("causes".to_string()).or_insert_with(|| serde_json::json!([]));
    if let Some(arr) = causes.as_array_mut() { if !arr.iter().any(|v| v.as_str() == Some(code)) { arr.push(serde_json::json!(code)); } }
}

/// Record one µs timing measured since `started` (probe/restore/compile/finalize).
pub(crate) fn census_us(module: &str, field: &str, started: Instant) {
    let mut m = CensusRecord::new(); m.insert(field.to_string(), serde_json::Value::from(started.elapsed().as_micros() as u64));
    census_update(module, serde_json::Value::Object(m));
}

/// A whole-build CAS hit short-circuited the scheduler: record it separately, with no invented
/// module events.
pub(crate) fn census_whole_build_hit(elapsed_ms: u128, linked: usize) {
    if !census_enabled() { return; }
    let mut st = census_state(); st.whole_build_hit = true;
    let rec = serde_json::json!({"v": 1, "run": st.run.clone(), "kind": "whole_build_hit", "outcome": "cas", "elapsed_ms": elapsed_ms as u64, "materialized_files": linked});
    if let Ok(line) = serde_json::to_string(&rec) { eprintln!("{line}"); }
}

/// Attribute the direct refusal causes derivable from the frozen source analysis. `elab_effect` is
/// recorded only for elaboration host effects *beyond* pure `@[csimp]`/`@[implemented_by]`/
/// `@[extern]` (those carry their own policy/extern causes), and the pinned-read signal only for
/// nodes not exempt from the pinned rules.
fn census_note_analysis_causes(module_name: &str, analysis: &CachedSourceAnalysis, is_git_pinned: bool, is_untrusted: bool) {
    let f = analysis.root_runtime_flags;
    if analysis.hygiene.waived_as_test_module(module_name) || crate::splitter::hygiene_negative_control_module(module_name) { census_cause(module_name, "test_or_waiver"); }
    let untrusted_audit = analysis.invoked_audited_modules.iter().any(|m| is_untrusted || !crate::splitter::host_effects_trusted(m));
    if analysis.reads_host_state_non_audited
        || (analysis.pinned_reads_host_state_non_audited && !is_git_pinned)
        || untrusted_audit
    {
        census_cause(module_name, "host_read");
    }
    if analysis.elab_host_effects_allow_pure_macros && !(f.has_csimp || f.has_implemented_by || f.has_extern_or_unsafe_io) { census_cause(module_name, "elab_effect"); }
    if f.has_extern_or_unsafe_io { census_cause(module_name, "extern_or_unsafe_io"); }
    if f.has_csimp && !crate::splitter::has_nonempty_policy_env("TURBO_LEAN_ALLOWED_CSIMP") { census_cause(module_name, "policy_csimp"); }
    if f.has_implemented_by && !crate::splitter::has_nonempty_policy_env("TURBO_LEAN_ALLOWED_IMPLEMENTED_BY") { census_cause(module_name, "policy_implemented_by"); }
}

/// True when `module` already recorded at least one cause and every one of them is policy-tier
/// (unallowlisted `@[csimp]`/`@[implemented_by]`): its taint is a policy decision, not a hard
/// host effect, so importers inherit `dep_policy` rather than `dep_hard`. Empty/absent causes
/// (census off, or refusal decided on the non-analysis fallback path) classify hard.
pub(crate) fn census_causes_all_policy(module: &str) -> bool {
    if !census_enabled() { return false; }
    let st = census_state();
    st.records.get(module).and_then(|r| r.get("causes")).and_then(|c| c.as_array())
        .is_some_and(|a| !a.is_empty() && a.iter().all(|v| matches!(v.as_str(), Some("policy_csimp" | "policy_implemented_by"))))
}

#[cfg(test)]
#[test]
pub(super) fn unusable_system_sandbox_never_falls_back_to_project_bwrap() -> Result<()> {
    use std::os::unix::fs::PermissionsExt;
    let root = std::env::temp_dir().join(format!(
        "turbo-bwrap-shim-{}-{}",
        std::process::id(),
        crate::pack::next_tmp_id()
    ));
    fs::create_dir_all(&root)?;
    let shim = root.join("bwrap");
    let marker = root.join("executed");
    fs::write(
        &shim,
        format!("#!/bin/sh\ntouch '{}'\nexit 0\n", marker.display()),
    )?;
    fs::set_permissions(&shim, fs::Permissions::from_mode(0o755))?;
    assert!(Command::new(&shim).status()?.success());
    fs::remove_file(&marker)?;
    // An absolute, executable system candidate fails its probe; neither a bare
    // PATH fallback nor an absolute checkout shim may replace it.
    assert!(
        probe_bwrap_candidates(&root, &["/usr/bin/false", "bwrap", shim.to_str().unwrap()])
            .is_none()
    );
    assert!(!marker.exists());
    fs::remove_dir_all(root)?;
    Ok(())
}

pub(crate) fn canonicalize_path_with_missing_tail(p: &Path) -> Result<PathBuf> {
    if !p.is_absolute()
        || p.components()
            .any(|c| matches!(c, std::path::Component::ParentDir))
    {
        anyhow::bail!(
            "Search path entry `{}` must be absolute and contain no `..`",
            p.display()
        );
    }
    let mut cur = p;
    let mut tail_names: Vec<std::ffi::OsString> = Vec::new();
    // A dangling symlink is not a missing tail: canonicalizing it below fails closed.
    while fs::symlink_metadata(cur).is_err() {
        let fname = cur.file_name().ok_or_else(|| {
            anyhow::anyhow!("Cannot resolve non-existent root path `{}`", p.display())
        })?;
        tail_names.push(fname.to_os_string());
        cur = cur
            .parent()
            .ok_or_else(|| anyhow::anyhow!("Cannot resolve parent of path `{}`", p.display()))?;
    }
    let mut canon = cur.canonicalize().with_context(|| {
        format!(
            "Failed to canonicalize existing ancestor `{}` of `{}`",
            cur.display(),
            p.display()
        )
    })?;
    for name in tail_names.into_iter().rev() {
        canon.push(name);
    }
    Ok(canon)
}

/// [`canonicalize_path_with_missing_tail`] with resolved prefixes shared across calls (H-B11):
/// `realpath(p) = realpath(parent)/name` when `p` exists and is not a symlink, and a missing `p`
/// keeps its name below its resolved parent, so siblings resolve with one `lstat` each instead of
/// a `readlink` per component. A symlink still goes through `canonicalize` (a dangling one fails
/// closed). `memo` must not outlive the filesystem state it was built from (one preflight).
pub(crate) fn canonicalize_path_with_missing_tail_memo(
    p: &Path, memo: &mut std::collections::HashMap<PathBuf, PathBuf>,
) -> Result<PathBuf> {
    if let Some(hit) = memo.get(p) {
        return Ok(hit.clone());
    }
    if !p.is_absolute() || p.components().any(|c| matches!(c, std::path::Component::ParentDir | std::path::Component::CurDir)) {
        return canonicalize_path_with_missing_tail(p);
    }
    let split = || p.parent().zip(p.file_name());
    let resolved = match fs::symlink_metadata(p) {
        Err(_) => match split() {
            Some((parent, name)) => canonicalize_path_with_missing_tail_memo(parent, memo)?.join(name),
            None => return canonicalize_path_with_missing_tail(p),
        },
        Ok(meta) if !meta.file_type().is_symlink() => match split() {
            Some((parent, name)) => canonicalize_path_with_missing_tail_memo(parent, memo)?.join(name),
            None => p.canonicalize()?,
        },
        Ok(_) => p.canonicalize().with_context(|| format!("Failed to canonicalize symlink `{}`", p.display()))?,
    };
    memo.insert(p.to_owned(), resolved.clone());
    Ok(resolved)
}

/// Roots an untrusted build may use as package roots: the checkout, plus directories the
/// operator lists in `TURBO_LEAN_TRUSTED_PACKAGES_DIR` (e.g. a shared `.lake/packages` cache).
pub(super) fn untrusted_package_roots(canon_dir: &Path) -> Vec<PathBuf> {
    let mut roots = vec![canon_dir.to_path_buf()];
    if let Some(v) = std::env::var_os("TURBO_LEAN_TRUSTED_PACKAGES_DIR") {
        roots.extend(
            std::env::split_paths(&v)
                .filter(|p| p.is_absolute())
                .filter_map(|p| p.canonicalize().ok()),
        );
    }
    roots
}

/// Fail closed unless every directory a native build writes to (package build directories and
/// each module's artifact directories) lies inside its package root. Untrusted builds also
/// resolve symlinks and require each package root inside the checkout or a trusted packages dir.
pub(super) fn validate_build_write_dirs(
    cfg: &ProjectConfig,
    dag: &ModuleDag,
    canon_dir: &Path,
    is_untrusted: bool,
) -> Result<()> {
    if !is_untrusted {
        ensure_caller_lean_path_utf8()?;
    }
    let roots = untrusted_package_roots(canon_dir);
    let check = |pkg_root: &Path, dir: &Path| -> Result<()> {
        let lexical_ok = dir.starts_with(pkg_root)
            && !dir
                .components()
                .any(|c| matches!(c, std::path::Component::ParentDir));
        let canonical_ok = !is_untrusted
            || (|| -> Result<bool> {
                let canon_root = pkg_root.canonicalize()?;
                Ok(roots.iter().any(|r| canon_root.starts_with(r))
                    && canonicalize_path_with_missing_tail(dir)?.starts_with(&canon_root))
            })()
            .unwrap_or(false);
        if !(lexical_ok && canonical_ok) {
            anyhow::bail!(
                "Refusing to write build outputs to `{}`: outside package `{}`: fail-closed build path gate",
                dir.display(),
                pkg_root.display()
            );
        }
        Ok(())
    };
    for pkg in std::iter::once(&cfg.root_pkg).chain(&cfg.dep_pkgs) {
        let build = pkg.build_root();
        for dir in [
            build.join(&pkg.bin_dir),
            build.join(&pkg.lean_lib_dir),
            build.join(&pkg.native_lib_dir),
            build.join(&pkg.ir_dir),
            pkg.pkg_root.join(".lake/build"),
        ] {
            check(&pkg.pkg_root, &dir)?;
        }
    }
    for sl in &dag.shared_libs {
        if let Some(pkg) = std::iter::once(&cfg.root_pkg)
            .chain(&cfg.dep_pkgs)
            .find(|p| p.pkg_root == sl.pkg_root)
        {
            check(&pkg.pkg_root, sl.path.parent().unwrap_or(&sl.path))?;
        }
    }
    for node in dag.nodes.values() {
        check(&node.pkg_root, &node.pkg_root.join(".lake/build"))?;
        for p in [&node.olean_path, &node.ilean_path, &node.c_path] {
            check(&node.pkg_root, p.parent().unwrap_or(p))?;
        }
        if let Some(so_p) = module_dynlib_so_path(node) {
            check(&node.pkg_root, so_p.parent().unwrap_or(&so_p))?;
        }
    }
    Ok(())
}

pub(crate) fn validate_untrusted_sandbox_search_paths(
    cfg: &ProjectConfig,
    tc_prefix: &Path,
    lean_path_env: &str,
    ld_library_path_env: &str,
) -> Result<()> {
    let canon_tc = tc_prefix.canonicalize().with_context(|| {
        format!(
            "Failed to canonicalize toolchain prefix `{}`",
            tc_prefix.display()
        )
    })?;
    let canon_root_pkg = cfg.root_pkg.pkg_root.canonicalize().with_context(|| {
        format!(
            "Failed to canonicalize root package `{}`",
            cfg.root_pkg.pkg_root.display()
        )
    })?;
    let mut canon_deps: Vec<PathBuf> = Vec::with_capacity(cfg.dep_pkgs.len());
    for dp in &cfg.dep_pkgs {
        canon_deps.push(dp.pkg_root.canonicalize().with_context(|| {
            format!(
                "Failed to canonicalize dependency package `{}`",
                dp.pkg_root.display()
            )
        })?);
    }
    for env_val in [lean_path_env, ld_library_path_env] {
        for entry in env_val.split(':').filter(|s| !s.is_empty()) {
            let p = Path::new(entry);
            let Ok(canon_entry) = canonicalize_path_with_missing_tail(p) else {
                anyhow::bail!(
                    "Invalid or unbound search path entry `{}` in untrusted sandbox: fail-closed sandbox gate",
                    entry
                );
            };
            let is_bound_root = canon_entry.starts_with(&canon_tc)
                || canon_entry.starts_with(&canon_root_pkg)
                || canon_deps.iter().any(|dp| canon_entry.starts_with(dp));
            if !is_bound_root {
                anyhow::bail!(
                    "Invalid or unbound search path entry `{}` (canonical `{}`) in untrusted sandbox: fail-closed sandbox gate",
                    entry,
                    canon_entry.display()
                );
            }
        }
    }
    Ok(())
}

pub(crate) fn per_worker_lean_num_threads(
    raw_env: Option<&str>,
    host_cores: usize,
    compile_pool_size: usize,
) -> usize {
    let pool = compile_pool_size.max(1);
    let cores = host_cores.max(1);
    let configured = raw_env
        .and_then(|s| s.trim().parse::<usize>().ok())
        .filter(|&n| n > 0);
    if pool <= 1 {
        configured.unwrap_or(cores)
    } else {
        let fair_share = (cores / pool).max(1);
        configured.map_or(fair_share, |c| c.min(fair_share))
    }
}

/// Fair-share per-worker `LEAN_NUM_THREADS` / `-j` budget.
///
/// Prevents `pool * configured` thread oversubscription on both trusted and untrusted
/// (`bwrap`) builds. The share is `div_ceil(cores, pool)` with no slack giveback: the
/// scheduler marks nearly every module critical, and leftover cores (`7 % 4`) used to
/// become extra threads on every worker. A configured `LEAN_NUM_THREADS` is a cap, never
/// a floor, including when one worker is in flight. Untrusted builds stay `<= 4` so
/// 256 MiB per-thread stacks plus `.olean` mappings fit the 12 GiB `RLIMIT_DATA` cap.
pub(crate) fn per_worker_lean_num_threads_with_slack(
    raw_env: Option<&str>,
    host_cores: usize,
    active_workers: usize,
    _is_critical_path: bool,
    is_untrusted: bool,
) -> usize {
    let pool = active_workers.max(1);
    let cores = host_cores.max(1);
    let share = cores.div_ceil(pool).max(1).min(cores);
    let budget = if is_untrusted { share.min(4) } else { share };
    let configured = raw_env
        .and_then(|s| s.trim().parse::<usize>().ok())
        .filter(|&n| n > 0);
    configured.map_or(budget, |c| c.min(budget)).max(1)
}

/// The exact per-worker Lean task-thread count the stock `lean` command receives
/// (`LEAN_NUM_THREADS` env / `-j`), shared with the CoW request so a forked child's
/// `lean_init_task_manager_using` matches stock argument-for-argument (F2).
pub(crate) fn effective_lean_num_threads(active_workers: usize, is_critical_path: bool, is_untrusted: bool) -> usize {
    let raw_env = if is_untrusted { None } else { std::env::var("LEAN_NUM_THREADS").ok() };
    per_worker_lean_num_threads_with_slack(raw_env.as_deref(), std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4), active_workers, is_critical_path, is_untrusted)
}

#[cfg_attr(not(test), allow(dead_code))]
#[allow(clippy::too_many_arguments)]
pub(super) fn build_module_compile_command(
    cfg: &ProjectConfig,
    node: &ModuleNode,
    tmp_dir: &Path,
    tmp_olean: &Path,
    tmp_ilean: &Path,
    tmp_c: &Path,
    tmp_setup: &Path,
    lean_path_env: &str,
    ld_library_path_env: &str,
    is_untrusted: bool,
    bwrap_bin: Option<&Path>,
    compile_pool_size: usize,
    local_only: bool,
) -> Result<Command> {
    build_module_compile_command_with_priority(
        cfg,
        node,
        tmp_dir,
        tmp_olean,
        tmp_ilean,
        tmp_c,
        tmp_setup,
        lean_path_env,
        ld_library_path_env,
        is_untrusted,
        bwrap_bin,
        compile_pool_size,
        false,
        local_only,
    )
}

#[allow(clippy::too_many_arguments)]
pub(super) fn build_module_compile_command_with_priority(
    cfg: &ProjectConfig,
    node: &ModuleNode,
    tmp_dir: &Path,
    tmp_olean: &Path,
    tmp_ilean: &Path,
    tmp_c: &Path,
    tmp_setup: &Path,
    lean_path_env: &str,
    ld_library_path_env: &str,
    is_untrusted: bool,
    bwrap_bin: Option<&Path>,
    active_workers: usize,
    is_critical_path: bool,
    local_only: bool,
) -> Result<Command> {
    let stack_kb = if is_untrusted {
        "262144".to_string()
    } else {
        std::env::var("LEAN_STACK_SIZE_KB").unwrap_or_else(|_| "262144".to_string())
    };
    let lean_threads = effective_lean_num_threads(active_workers, is_critical_path, is_untrusted);
    let lean_threads_str = lean_threads.to_string();
    let mut plugin_boot_env = HashMap::new();
    plugin_boot_env.insert("ELAN_TOOLCHAIN".to_string(), cfg.toolchain.clone());
    plugin_boot_env.insert("LD_LIBRARY_PATH".to_string(), ld_library_path_env.to_string());
    // Trust model (Position (a)): in `--mode untrusted`, `--allow-macro-cmd` is forcibly disabled
    // and compilation runs inside `bwrap`; in trusted mode, clean git-pinned manifest packages
    // (`node_is_git_pinned_manifest_package`) are trusted code (their `initialize` / `elab` code
    // runs with host privileges even without `--allow-macro-cmd`), while non-pinned workspace
    // nodes load `PoisonGatePlugin` in-process so syntax-quoted `run_*` cannot execute via parser
    // recovery or two-process divergence.
    let mut poison_eval = false;
    let mut require_plugin = false;
    if !is_untrusted
        && crate::splitter::allow_macro_cmd_enabled()
        && !node_is_git_pinned_manifest_package(cfg, node)
    {
        require_plugin = true;
        let raw_src = fs::read_to_string(&node.src_path).with_context(|| {
            format!(
                "Failed to read `{}` before `--allow-macro-cmd` compilation gate",
                node.src_path.display()
            )
        })?;
        if raw_src.contains("run_cmd")
            || raw_src.contains("run_elab")
            || raw_src.contains("run_meta")
        {
            splitter::reject_checking_weakening(&raw_src)?;
            poison_eval = true;
        }
    }
    let poison_plugin = crate::zygote::resolve_stock_lean_poison_plugin(
        &crate::shm_cache::cache_root(),
        &cfg.lean_bin,
        &plugin_boot_env,
        poison_eval,
        require_plugin,
    )?;
    let slean_bin = if is_untrusted { None } else { super::active_slean_backend_bin()? };
    if slean_bin.is_some() && (require_plugin || poison_plugin.is_some()) {
        anyhow::bail!(
            "`--slean-backend` cannot compile module `{}` when `--allow-macro-cmd` / `PoisonGatePlugin` is required",
            node.module_name
        );
    }

    let mut cmd = if is_untrusted {
        let bwrap_path = bwrap_bin.ok_or_else(|| {
            anyhow::anyhow!(
                "Untrusted module compilation requires a working bubblewrap (`bwrap`) sandbox: fail-closed sandbox gate"
            )
        })?;
        let tc_prefix = cfg
            .toolchain_lib
            .parent()
            .filter(|p| p.is_dir() && p.is_absolute() && *p != Path::new("/"))
            .ok_or_else(|| {
                anyhow::anyhow!(
                    "Invalid toolchain prefix `{}` for bubblewrap sandbox: fail-closed sandbox gate",
                    cfg.toolchain_lib.display()
                )
            })?;
        validate_untrusted_sandbox_search_paths(
            cfg,
            tc_prefix,
            lean_path_env,
            ld_library_path_env,
        )?;
        let mut c = Command::new(bwrap_path);
        c.args([
            "--unshare-all",
            "--new-session",
            "--die-with-parent",
            "--clearenv",
            "--setenv",
            "PATH",
            "/usr/bin:/bin",
            "--setenv",
            "LEAN_PATH",
            lean_path_env,
            "--setenv",
            "LEAN_NUM_THREADS",
            &lean_threads_str,
            "--setenv",
            "LEAN_STACK_SIZE_KB",
            &stack_kb,
        ]);
        #[cfg(target_os = "linux")]
        let landlock = crate::zygote::use_landlock();
        #[cfg(not(target_os = "linux"))]
        let landlock = false;
        if !landlock && !ld_library_path_env.is_empty() {
            c.args(["--setenv", "LD_LIBRARY_PATH", ld_library_path_env]);
        }
        c.args(["--dev", "/dev", "--proc", "/proc", "--tmpfs", "/tmp"]);
        for sys_p in [
            "/usr",
            "/bin",
            "/lib",
            "/lib64",
            "/nix",
            "/run/current-system/sw",
            "/etc/ld.so.cache",
            "/etc/localtime",
        ] {
            c.args(["--ro-bind-try", sys_p, sys_p]);
        }
        c.arg("--ro-bind").arg(tc_prefix).arg(tc_prefix);
        c.arg("--ro-bind")
            .arg(&cfg.root_pkg.pkg_root)
            .arg(&cfg.root_pkg.pkg_root);
        for dp in &cfg.dep_pkgs {
            if !dp.pkg_root.starts_with(&cfg.root_pkg.pkg_root) {
                c.arg("--ro-bind").arg(&dp.pkg_root).arg(&dp.pkg_root);
            }
        }
        if let Some(plugin_dir) = poison_plugin.as_ref().and_then(|p| p.parent()) {
            if !plugin_dir.starts_with(&cfg.root_pkg.pkg_root)
                && !plugin_dir.starts_with(tc_prefix)
                && !plugin_dir.starts_with(tmp_dir)
            {
                c.arg("--ro-bind").arg(plugin_dir).arg(plugin_dir);
            }
        }
        c.arg("--bind").arg(tmp_dir).arg(tmp_dir);
        c.arg("--chdir").arg(&node.pkg_root);
        #[cfg(target_os = "linux")]
        if landlock {
            let mut ro = vec![Path::new("/nix"), Path::new("/run/current-system/sw"),
                tc_prefix, cfg.root_pkg.pkg_root.as_path()];
            ro.extend(cfg.dep_pkgs.iter().map(|dp| dp.pkg_root.as_path()));
            ro.extend(poison_plugin.as_ref().and_then(|p| p.parent()));
            crate::zygote::append_landlock_launcher(&mut c, &ro, Some(tmp_dir), ld_library_path_env)?;
            c.arg("--");
        }
        c.arg(&cfg.lean_bin);
        scrub_untrusted_env(&mut c);
        c
    } else {
        let compiler_bin = slean_bin.as_deref().unwrap_or(&cfg.lean_bin);
        let mut c = Command::new(compiler_bin);
        c.current_dir(&node.pkg_root);
        // W1.5-WARM-B (review 26582022): the trusted child inherits exactly the environment the
        // `local-policy-v1` identity hashes — the narrow volatile/secret/launcher scrubber
        // (`LD_PRELOAD`, `LD_AUDIT`, `LAKE`, …) applies here as well as at hash time, so nothing
        // reaches compilation unhashed and unscrubbed. W2-WARM-LOCAL-REUSE (Astra v1): the
        // extended ambient scrubber (`TURBO_LEAN_*`, `CLAUDE*`, `SANDBOXED_*`, `AI_AGENT`,
        // `CARGO_*`, `RUSTUP_*`, CI session vars) applies strictly to `LocalOnly` compiles — the
        // only class whose identity hashes `local_policy_child_env` and the only class proven
        // `mask_is_policy_only` (zero host-read/elab-effect bits) — matching the hashed env on
        // both sides (hash == exec). Every non-`LocalOnly` compile (`Never` / host-read / audited)
        // keeps 100% of its original parent env contract. The `LEAN_STACK_SIZE_KB` /
        // `LEAN_NUM_THREADS` overrides below are re-applied after the scrub.
        let ambient_scrub = if local_only { super::freshness::local_policy_env_scrubbed_local_only } else { super::freshness::local_policy_env_scrubbed };
        for (k, _) in std::env::vars_os() {
            let ks = k.to_string_lossy();
            if ambient_scrub(&ks) || (slean_bin.is_some() && ks.to_ascii_uppercase().starts_with("SLEAN_")) {
                c.env_remove(&k);
            }
        }
        c.env("PATH", verifier_path(compiler_bin))
            .env("LEAN_PATH", lean_path_env)
            .env("LD_LIBRARY_PATH", ld_library_path_env)
            .env("LEAN_STACK_SIZE_KB", &stack_kb)
            .env("LEAN_NUM_THREADS", &lean_threads_str);
        if slean_bin.is_some() {
            c.env("SLEAN_PACK", "0")
                .env("SLEAN_CDN", "0")
                .env("SLEAN_PROOF_CACHE", "0");
        }
        c
    };
    // When `is_untrusted`, pass Lean's `-M 4096 -j <lean_threads>` (4096 MB internal allocator
    // limit and fair-share task threads capped at `<= 4` so 256 MB per-thread stacks + imported
    // `.olean` mappings fit inside the 12 GiB `RLIMIT_DATA` cap without oversubscribing cores)
    // after `cfg.lean_bin` in addition to the OS-level `RLIMIT_DATA` enforced in `run_command_with_timeout`.
    if is_untrusted {
        cmd.args(["-M", "4096", "-j", &lean_threads_str]);
    }
    // Lake passes `weakLeanArgs` before `moreLeanArgs`.
    for arg in &node.weak_args {
        cmd.arg(verification_lake_arg(arg));
    }
    for arg in &node.strong_args {
        cmd.arg(verification_lake_arg(arg));
    }
    if let Some(ref plugin) = poison_plugin {
        cmd.arg(format!("--plugin={}", plugin.display()));
    }
    // `--json`: one structured message per line, so positions and severities (info messages
    // have no text header) survive into the module's cached log, as with Lake.
    cmd.arg("--json")
        .arg("-Dwarn.sorry=true")
        .arg("-Ddebug.skipKernelTC=false")
        .arg(&node.src_path)
        .arg("-R")
        .arg(&node.src_root)
        .arg("-o")
        .arg(tmp_olean)
        .arg("-i")
        .arg(tmp_ilean)
        .arg("--setup")
        .arg(tmp_setup);
    if node.needs_c {
        cmd.arg("-c").arg(tmp_c);
    }
    Ok(cmd)
}

pub(super) type ModuleCompileOutput = (i64, String, String);
pub(super) type StagedModuleCompileOutput = (i64, String, TempDirGuard);

/// Per-module / per-shard compile timeout in seconds (`TURBO_LEAN_MODULE_TIMEOUT_SECS`,
/// defaulting to 300 s and clamped in untrusted mode to `[15, 600]` so heavy proof modules
/// do not spuriously fail on shared 4-vCPU CI runners while untrusted builds remain bounded).
pub(crate) fn module_compile_timeout_secs_from(raw_env: Option<&str>, is_untrusted: bool) -> u64 {
    let configured = raw_env
        .and_then(|s| s.trim().parse::<u64>().ok())
        .filter(|&n| n > 0)
        .unwrap_or(300);
    if is_untrusted {
        configured.clamp(15, 600)
    } else {
        configured
    }
}

pub(crate) fn module_compile_timeout_secs(is_untrusted: bool) -> u64 {
    module_compile_timeout_secs_from(
        std::env::var("TURBO_LEAN_MODULE_TIMEOUT_SECS")
            .ok()
            .as_deref(),
        is_untrusted,
    )
}

#[allow(clippy::too_many_arguments)]
pub(super) fn compile_single_module_staged(
    cfg: &ProjectConfig,
    dag: &ModuleDag,
    node: &ModuleNode,
    lean_path_env: &str,
    ld_library_path_env: &str,
    is_untrusted: bool,
    bwrap_bin: Option<&Path>,
    preserve_lake: bool,
    compile_pool_size: usize,
) -> Result<StagedModuleCompileOutput> {
    // Outside the scheduler's local-policy loop no `local-policy-v1` identity is hashed for these
    // compiles, so they always take the narrow (non-`LocalOnly`) parent-env scrubber.
    compile_single_module_staged_with_priority(
        cfg,
        dag,
        node,
        &node.pkg_root,
        lean_path_env,
        ld_library_path_env,
        is_untrusted,
        bwrap_bin,
        preserve_lake,
        compile_pool_size,
        false,
        false,
        None,
    )
}

#[allow(clippy::too_many_arguments)]
pub(super) fn compile_single_module_staged_with_priority(
    cfg: &ProjectConfig,
    dag: &ModuleDag,
    node: &ModuleNode,
    stage_root: &Path,
    lean_path_env: &str,
    ld_library_path_env: &str,
    is_untrusted: bool,
    bwrap_bin: Option<&Path>,
    preserve_lake: bool,
    active_workers: usize,
    is_critical_path: bool,
    local_only: bool,
    pool: Option<&BuildZygotePool>,
) -> Result<StagedModuleCompileOutput> {
    let t0 = Instant::now();
    record_scheduler_test_event(
        "compile_subprocess_start",
        std::slice::from_ref(&node.module_name),
    );
    let pid = std::process::id();
    let seq = crate::pack::next_tmp_id();
    let build_root = stage_root.join(".lake/build");
    fs::create_dir_all(&build_root)?;
    let rel_slash = module_name_to_rel_slash(&node.module_name);
    let tmp_dir = build_root.join(format!(
        ".turbo_mod_tmp_{}_{}_{}",
        pid,
        seq,
        rel_slash.replace('/', "_")
    ));
    let _ = fs::remove_dir_all(&tmp_dir);
    fs::create_dir_all(&tmp_dir)?;
    let tmp_guard = TempDirGuard(tmp_dir.clone());
    let tmp_olean = tmp_dir.join(format!("{}.olean", rel_slash));
    let tmp_ilean = tmp_dir.join(format!("{}.ilean", rel_slash));
    let tmp_c = tmp_dir.join(format!("{}.c", rel_slash));
    let tmp_setup = tmp_dir.join(format!("{}.setup.json", rel_slash));
    if let Some(parent) = tmp_olean.parent() {
        fs::create_dir_all(parent)?;
    }
    let setup_json = build_setup_json(cfg, dag, node, None, None)?;
    let setup_bytes = serde_json::to_vec(&setup_json)?;
    fs::write(&tmp_setup, &setup_bytes)?;
    if !preserve_lake {
        write_ephemeral_sidecar_atomic(&module_setup_json_path(node), &setup_bytes)?;
    }
    let mut cmd = build_module_compile_command_with_priority(
        cfg,
        node,
        &tmp_dir,
        &tmp_olean,
        &tmp_ilean,
        &tmp_c,
        &tmp_setup,
        lean_path_env,
        ld_library_path_env,
        is_untrusted,
        bwrap_bin,
        active_workers,
        is_critical_path,
        local_only,
    )?;
    let timeout_secs = module_compile_timeout_secs(is_untrusted);
    // W2-BUILD-ZYGOTE: exact-header CoW attempt first; on any refusal the stock subprocess below
    // runs unchanged. `local_only` compiles keep their scrubbed parent-env contract. The forked
    // child receives the stock command's exact `lean_threads` (F2 argument parity).
    let lean_threads = effective_lean_num_threads(active_workers, is_critical_path, is_untrusted);
    let cow_out = if local_only {
        None
    } else {
        pool.and_then(|p| p.try_dispatch(cfg, dag, node, &tmp_olean, &tmp_ilean, lean_path_env, ld_library_path_env, std::time::Duration::from_secs(timeout_secs), lean_threads))
    };
    let (stdout_str, stderr_str) = if let Some(s) = cow_out {
        (s, String::new())
    } else {
        let output = run_command_with_timeout(&mut cmd, std::time::Duration::from_secs(timeout_secs), is_untrusted)
            .map_err(|e| label_module_compile_run_err(e, &cfg.lean_bin, &node.module_name, timeout_secs))?;
        let so = String::from_utf8_lossy(&output.stdout).to_string();
        let se = String::from_utf8_lossy(&output.stderr).to_string();
        if !output.status.success() {
            record_scheduler_test_event("compile_subprocess_end", std::slice::from_ref(&node.module_name));
            anyhow::bail!(
                "Native Lean compilation failed for module `{}` ({}):\n{}\n{}",
                node.module_name,
                node.src_path.display(),
                format_trace_log_like_lean(&parse_lean_diagnostics_for_lake(cfg, node, &so)).trim(),
                se.trim()
            );
        }
        (so, se)
    };
    record_scheduler_test_event("compile_subprocess_end", std::slice::from_ref(&node.module_name));
    if stdout_str.contains("declaration uses ") || stderr_str.contains("declaration uses ") {
        anyhow::bail!(
            "Native Lean compilation rejected module `{}` ({}) due to `sorry` axiom usage",
            node.module_name,
            node.src_path.display()
        );
    }
    let tmp_srv = PathBuf::from(format!("{}.server", tmp_olean.display()));
    let tmp_priv = PathBuf::from(format!("{}.private", tmp_olean.display()));
    let is_regular_nonempty_in_tmp =
        |p: &Path| -> bool { p.starts_with(&tmp_dir) && is_regular_nonempty_file(p) };
    let has_olean = is_regular_nonempty_in_tmp(&tmp_olean);
    let has_ilean = is_regular_nonempty_in_tmp(&tmp_ilean);
    let has_srv = is_regular_nonempty_in_tmp(&tmp_srv);
    let has_priv = is_regular_nonempty_in_tmp(&tmp_priv);
    let has_c = is_regular_nonempty_in_tmp(&tmp_c);
    let artifacts_ok = c_abi::verify_module_artifact_set(
        has_olean,
        has_ilean,
        node.is_module,
        has_srv,
        has_priv,
        node.needs_c,
        has_c,
    );
    if !artifacts_ok {
        anyhow::bail!(
            "C-ABI gate `turbo_spec_verify_module_artifact_set` failed after compiling `{}` (olean={}, ilean={}, is_module={}, srv={}, priv={}, needs_c={}, c={})",
            node.module_name,
            has_olean,
            has_ilean,
            node.is_module,
            has_srv,
            has_priv,
            node.needs_c,
            has_c
        );
    }
    let dur_ms = t0.elapsed().as_millis() as i64;
    Ok((dur_ms, stdout_str, tmp_guard))
}

/// `check` / trusted `pr-verify` gate: every non-toolchain `.olean` that `target_files`
/// transitively import (project-local or dependency, however it was built) must carry current
/// kernel-replay authority in `TurboStore` (`kernel_replayed_oleans` keyed by freshly hashed
/// on-disk `.olean`+`.ilean` bytes, `ZYGOTE_REPLAY_VERSION`, and `lean_githash`) or be
/// independently replayed now. Checkout manifests (`.turbo_verified_sources.json`) are freshness
/// metadata only and never grant replay authority. Fails closed.
/// Verify that an imported non-toolchain module belonging to the workspace root package or one
/// of its dependency packages resolves unambiguously to a `.lean` source file whose directives
/// satisfy checking-weakening and native-decide hygiene gates. Fails closed if a workspace or
/// dependency package `.olean` artifact lacks a resolvable `.lean` source or fails source hygiene.
pub(crate) struct PreCanonPkgDirs { pkg_dirs: Vec<(PathBuf, PathBuf)>, root_lib: PathBuf, root_pkg: PathBuf, packages: PathBuf }
impl PreCanonPkgDirs {
    pub(crate) fn new(cfg: &ProjectConfig) -> Self { let c = |p: PathBuf| p.canonicalize().unwrap_or(p); Self { pkg_dirs: std::iter::once(&cfg.root_pkg).chain(cfg.dep_pkgs.iter()).map(|p| (c(pkg_lean_lib_dir(p)), c(p.pkg_root.clone()))).collect(), root_lib: c(pkg_lean_lib_dir(&cfg.root_pkg)), root_pkg: c(cfg.root_pkg.pkg_root.clone()), packages: c(cfg.root_pkg.pkg_root.join(&cfg.root_pkg.packages_dir)) } }
}
pub(crate) fn verify_imported_package_module_source_hygiene(cfg: &ProjectConfig, mod_name: &str, olean_path: &Path, allowed_axioms: &[String]) -> Result<bool> { verify_package_module_source_hygiene_ext(cfg, mod_name, olean_path, allowed_axioms, false, false, None) }
pub(crate) fn verify_imported_package_module_source_hygiene_with_dirs(cfg: &ProjectConfig, mod_name: &str, olean_path: &Path, allowed_axioms: &[String], dirs: Option<&PreCanonPkgDirs>) -> Result<bool> { verify_package_module_source_hygiene_ext(cfg, mod_name, olean_path, allowed_axioms, false, false, dirs) }
pub(crate) fn imported_module_needs_policy_audit(cfg: &ProjectConfig, mod_name: &str, olean_path: &Path, allowed_axioms: &[String]) -> Result<bool> { verify_package_module_source_hygiene_ext(cfg, mod_name, olean_path, allowed_axioms, false, true, None) }
fn verify_package_module_source_hygiene(cfg: &ProjectConfig, mod_name: &str, olean_path: &Path, allowed_axioms: &[String], allow_root_exe: bool, audit_unpinned_deps: bool) -> Result<bool> { verify_package_module_source_hygiene_ext(cfg, mod_name, olean_path, allowed_axioms, allow_root_exe, audit_unpinned_deps, None) }
fn verify_package_module_source_hygiene_ext(cfg: &ProjectConfig, mod_name: &str, olean_path: &Path, allowed_axioms: &[String], allow_root_exe: bool, audit_unpinned_deps: bool, pre_dirs: Option<&PreCanonPkgDirs>) -> Result<bool> {
    let mut specs = Vec::new();
    let root_importable = resolve_importable_module_in_package(&cfg.root_pkg, true, mod_name);
    if let Some(root_spec) = root_importable.clone().or_else(|| {
        allow_root_exe
            .then(|| resolve_module_in_package(&cfg.root_pkg, true, mod_name))
            .flatten()
    }) {
        if root_importable.is_none() {
            let rel = module_name_to_rel_slash(mod_name);
            let pkg_head = rel.split('/').next().unwrap_or_default();
            anyhow::ensure!(
                (cfg.toolchain_lib_lean.as_os_str().is_empty()
                    || !dir_claims_module_prefix(&cfg.toolchain_lib_lean, pkg_head))
                    && !other_pkg_shadows_exe_prefix(cfg, &cfg.root_pkg.pkg_root, pkg_head)
                    && trusted_lean_path_dirs(cfg)
                        .iter()
                        .all(|d| !dir_claims_module_prefix(d, pkg_head)),
                "Non-importable executable root `{mod_name}` in `{}` shadows module prefix `{pkg_head}`: fail-closed",
                root_spec.pkg_name
            );
        }
        specs.push(root_spec);
    }
    for dp in &cfg.dep_pkgs {
        if let Some(dep_spec) = resolve_importable_module_in_package(dp, false, mod_name) {
            specs.push(dep_spec);
        }
    }
    if specs.len() > 1 {
        let pkg_names: Vec<&str> = specs.iter().map(|s| s.pkg_name.as_str()).collect();
        anyhow::bail!(
            "Ambiguous imported module `{mod_name}` resolved in multiple packages ({pkg_names:?}): fail-closed"
        );
    }
    let canon_or_self = |p: PathBuf| p.canonicalize().unwrap_or(p);
    let canon_olean = canon_or_self(olean_path.to_path_buf());
    let belongs_to_pkg = match pre_dirs { Some(d) => d.pkg_dirs.iter().any(|(lib, root)| canon_olean.starts_with(lib) || canon_olean.starts_with(root)), None => std::iter::once(&cfg.root_pkg).chain(cfg.dep_pkgs.iter()).any(|pkg| canon_olean.starts_with(&canon_or_self(pkg_lean_lib_dir(pkg))) || canon_olean.starts_with(&canon_or_self(pkg.pkg_root.clone()))) };
    let check_src_hygiene = |src_path: &Path, is_git_pinned_dep: bool| -> Result<()> {
        let hygiene = load_source_hygiene_cached(src_path).with_context(|| {
            format!("Failed to read `.lean` source `{}` for imported module `{mod_name}`: fail-closed", src_path.display())
        })?;
        let weak = if is_git_pinned_dep { hygiene.has_checking_weakening_option } else { hygiene.checking_weakening_for_module(mod_name) };
        anyhow::ensure!(
            !weak,
            "Soundness hygiene violation in imported module `{mod_name}` ({}): {:?}",
            src_path.display(), hygiene.disallowed_items_under(allowed_axioms)
        );
        anyhow::ensure!(
            is_git_pinned_dep || !hygiene.native_violation_under(allowed_axioms),
            "[TurboLean.KernelGate] native_decide/bv_decide in imported module `{mod_name}` ({}) is not admitted by the project's axiom allowlist",
            src_path.display()
        );
        anyhow::ensure!(
            !hygiene.has_trust_compiler,
            "Soundness hygiene violation (trustCompiler) in imported module `{mod_name}` ({})",
            src_path.display()
        );
        Ok(())
    };
    let Some(spec) = specs.into_iter().next() else {
        if belongs_to_pkg {
            // Standalone root-package `.lean` files outside Lake library/exe globs (e.g.
            // `TurboLean.lean` alongside `TurboLean.+`, or auxiliary scripts compiled by
            // `stock_statement_build`) still resolve unambiguously under a root-package source dir.
            let (rl_buf, rp_buf, pk_buf);
            let (canon_root_lib, canon_root_pkg, canon_packages) = match pre_dirs { Some(d) => (&d.root_lib, &d.root_pkg, &d.packages), None => { rl_buf = canon_or_self(pkg_lean_lib_dir(&cfg.root_pkg)); rp_buf = canon_or_self(cfg.root_pkg.pkg_root.clone()); pk_buf = canon_or_self(cfg.root_pkg.pkg_root.join(&cfg.root_pkg.packages_dir)); (&rl_buf, &rp_buf, &pk_buf) } };
            if canon_olean.starts_with(canon_root_lib)
                || (canon_olean.starts_with(canon_root_pkg) && !canon_olean.starts_with(canon_packages))
            {
                if let Some(standalone_src) = resolve_standalone_root_pkg_source(cfg, mod_name) {
                    check_src_hygiene(&standalone_src, false)?;
                    return Ok(true);
                }
            }
            anyhow::bail!(
                "Workspace/dependency `.olean` `{}` for imported module `{mod_name}` has no resolvable `.lean` source in project or dependency packages: fail-closed",
                olean_path.display()
            );
        }
        return Ok(audit_unpinned_deps);
    };
    anyhow::ensure!(
        earlier_pkg_lib_shadows(cfg, Some(&spec.build_lib_lean_dir), mod_name).is_none(),
        "Imported module `{mod_name}` in `{}` is shadowed by earlier package library directory: fail-closed",
        spec.pkg_name
    );
    if belongs_to_pkg {
        let canon_expected = canon_or_self(spec_olean_path(&spec));
        anyhow::ensure!(
            canon_olean == canon_expected,
            "Workspace/dependency `.olean` `{}` for imported module `{mod_name}` shadows owning package `{}` (`{}`): fail-closed",
            olean_path.display(), spec.pkg_name, canon_expected.display()
        );
    }
    let pinned_dep = !spec.is_root_pkg && is_git_pinned_manifest_package(cfg, &spec);
    check_src_hygiene(&spec.src_path, pinned_dep)?;
    Ok(spec.is_root_pkg
        || crate::splitter::module_has_allowed_ffi(mod_name)
        || (audit_unpinned_deps && !pinned_dep))
}

fn resolve_standalone_root_pkg_source(cfg: &ProjectConfig, mod_name: &str) -> Option<PathBuf> {
    let rel_slash = module_name_to_rel_slash(mod_name);
    let pkg_head = rel_slash.split('/').next().unwrap_or_default();
    if rel_slash.is_empty()
        || resolve_module_in_package(&cfg.root_pkg, true, mod_name).is_some()
        || is_builtin_toolchain_module(&cfg.toolchain_lib_lean, Some(&cfg.lean_githash), mod_name)
        || dir_claims_module_prefix(&cfg.toolchain_lib_lean, pkg_head)
        || cfg.dep_pkgs.iter().any(|dp| pkg_claims_module_prefix(dp, &pkg_lean_lib_dir(dp), pkg_head))
    {
        return None;
    }
    let canon = |p: PathBuf| p.canonicalize().unwrap_or(p);
    let base = cfg.root_pkg.pkg_root.join(&cfg.root_pkg.src_dir);
    let mut roots = vec![canon(base.clone()), canon(cfg.root_pkg.pkg_root.clone())];
    roots.extend(cfg.root_pkg.libs.iter().filter_map(|l| l.src_dir.as_ref()).map(|d| canon(base.join(d))));
    roots.sort();
    roots.dedup();
    let mut cands: Vec<PathBuf> = roots.into_iter().map(|r| r.join(format!("{rel_slash}.lean"))).filter(|p| p.is_file()).collect();
    (cands.len() == 1).then(|| cands.pop()).flatten()
}

fn resolve_module_source_for_macro_triggers(
    cfg: Option<&ProjectConfig>,
    fallback_project_dir: Option<&Path>,
    search_dirs: &[PathBuf],
    tc_lib: Option<&Path>,
    tc_gh: Option<&str>,
    mod_name: &str,
) -> Option<(PathBuf, bool)> {
    if let Some(c) = cfg {
        if let Some(root_spec) = resolve_importable_module_in_package(&c.root_pkg, true, mod_name) {
            return Some((root_spec.src_path, false));
        }
        for dp in &c.dep_pkgs {
            if let Some(dep_spec) = resolve_importable_module_in_package(dp, false, mod_name) {
                let is_pinned = is_git_pinned_manifest_package(c, &dep_spec);
                return Some((dep_spec.src_path, is_pinned));
            }
        }
        if let Some(src) = resolve_standalone_root_pkg_source(c, mod_name) {
            return Some((src, false));
        }
    } else if let Some(proj_dir) = fallback_project_dir {
        let rel_slash = module_name_to_rel_slash(mod_name);
        for cand in [
            proj_dir.join(format!("{rel_slash}.lean")),
            proj_dir.join("src").join(format!("{rel_slash}.lean")),
        ] {
            if cand.is_file() {
                return Some((cand, false));
            }
        }
    }
    if !search_dirs.is_empty() {
        if let Some(olean_path) = resolve_olean_along_search_dirs(search_dirs, mod_name) {
            if tc_lib.is_some_and(|t| is_verified_toolchain_olean_file(t, tc_gh, &olean_path)) {
                return None;
            }
            let cand = olean_path.with_extension("lean");
            if cand.is_file() {
                return Some((cand, false));
            }
        }
    }
    None
}

#[derive(Clone, Default)]
struct UpstreamMacroHazardSummary {
    triggers: BTreeSet<String>,
    has_delimiter_hazard: bool,
}

fn collect_module_macro_triggers_dfs(
    cfg: Option<&ProjectConfig>,
    fallback_project_dir: Option<&Path>,
    search_dirs: &[PathBuf],
    tc_lib: Option<&Path>,
    tc_gh: Option<&str>,
    mod_name: &str,
    memo: &mut HashMap<String, std::sync::Arc<UpstreamMacroHazardSummary>>,
    visiting: &mut HashSet<String>,
) -> Result<std::sync::Arc<UpstreamMacroHazardSummary>> {
    if let Some(hit) = memo.get(mod_name) {
        return Ok(std::sync::Arc::clone(hit));
    }
    if !visiting.insert(mod_name.to_string()) {
        return Ok(std::sync::Arc::new(UpstreamMacroHazardSummary::default()));
    }
    let res = (|| -> Result<std::sync::Arc<UpstreamMacroHazardSummary>> {
        let Some((src_path, is_git_pinned)) = resolve_module_source_for_macro_triggers(
            cfg,
            fallback_project_dir,
            search_dirs,
            tc_lib,
            tc_gh,
            mod_name,
        ) else {
            return Ok(std::sync::Arc::new(UpstreamMacroHazardSummary::default()));
        };
        let (imports, own_triggers, own_delim_hazard, own_has_quoted_cmd) =
            if let Ok(an) = load_source_analysis_cached(&src_path) {
                if crate::splitter::allow_macro_cmd_enabled()
                    && !is_git_pinned
                    && an.hygiene.effective_has_checking_weakening()
                {
                    anyhow::bail!(
                        "Soundness hygiene violation in imported module `{mod_name}` ({}): {}",
                        src_path.display(),
                        an.hygiene.disallowed_items().join(", ")
                    );
                }
                (
                    an.header.imports.clone(),
                    an.hygiene.quoted_macro_trigger_tokens.clone(),
                    an.hygiene.has_delimiter_syntax_atom,
                    an.hygiene.has_quoted_checking_weakening_cmd,
                )
            } else {
                let raw = fs::read_to_string(&src_path).with_context(|| {
                    format!(
                        "Failed to read imported module `{mod_name}` ({}) for macro hygiene check",
                        src_path.display()
                    )
                })?;
                let hdr = parse_header_info(&raw);
                let hyg = splitter::audit_hygiene(&splitter::strip_lean_comments(&raw));
                if crate::splitter::allow_macro_cmd_enabled()
                    && !is_git_pinned
                    && hyg.effective_has_checking_weakening()
                {
                    anyhow::bail!(
                        "Soundness hygiene violation in imported module `{mod_name}` ({}): {}",
                        src_path.display(),
                        hyg.disallowed_items().join(", ")
                    );
                }
                (
                    hdr.imports,
                    hyg.quoted_macro_trigger_tokens,
                    hyg.has_delimiter_syntax_atom,
                    hyg.has_quoted_checking_weakening_cmd,
                )
            };

        let mut upstream = UpstreamMacroHazardSummary::default();
        for imp in &imports {
            let sub = collect_module_macro_triggers_dfs(
                cfg,
                fallback_project_dir,
                search_dirs,
                tc_lib,
                tc_gh,
                imp,
                memo,
                visiting,
            )?;
            upstream.triggers.extend(sub.triggers.iter().cloned());
            upstream.has_delimiter_hazard |= sub.has_delimiter_hazard;
        }
        if !is_git_pinned {
            if upstream.has_delimiter_hazard && own_has_quoted_cmd {
                anyhow::bail!(
                    "Soundness hygiene violation in module `{mod_name}` ({}): macro-quoted checking-weakening command cannot be combined with upstream custom delimiter syntax",
                    src_path.display()
                );
            }
            if !upstream.triggers.is_empty() {
                let raw = fs::read_to_string(&src_path).with_context(|| {
                    format!(
                        "Failed to read imported module `{mod_name}` ({}) for macro hygiene check",
                        src_path.display()
                    )
                })?;
                let up_vec: Vec<String> = upstream.triggers.iter().cloned().collect();
                if let Some((ln, trig)) = splitter::find_macro_trigger_reference(&raw, &up_vec) {
                    anyhow::bail!(
                        "Soundness hygiene violation in module `{mod_name}` ({}:{}): invokes checking-weakening macro or helper `{trig}` imported from upstream module",
                        src_path.display(),
                        ln
                    );
                }
            }
        } else if !upstream.triggers.is_empty() {
            let raw = fs::read_to_string(&src_path).with_context(|| {
                format!(
                    "Failed to read imported git-pinned module `{mod_name}` ({}) for macro hygiene check",
                    src_path.display()
                )
            })?;
            let up_vec: Vec<String> = upstream.triggers.iter().cloned().collect();
            if splitter::find_macro_trigger_reference(&raw, &up_vec).is_some() {
                let transitive =
                    splitter::extract_transitive_macro_triggers_from_seeds(&raw, &up_vec);
                upstream.triggers.extend(transitive);
            }
        }
        upstream.triggers.extend(own_triggers);
        upstream.has_delimiter_hazard |= own_delim_hazard;
        Ok(std::sync::Arc::new(upstream))
    })();
    visiting.remove(mod_name);
    if let Ok(ref arc) = res {
        memo.insert(mod_name.to_string(), std::sync::Arc::clone(arc));
    }
    res
}

#[allow(clippy::too_many_arguments)]
fn verify_target_quoted_macro_cmd_parse(
    cfg: Option<&ProjectConfig>,
    fallback_project_dir: Option<&Path>,
    search_dirs: &[PathBuf],
    tc_lib: Option<&Path>,
    tc_gh: Option<&str>,
    tf: &Path,
    inline_opt: Option<&str>,
    imports: &[String],
    lean_path_opt: Option<&str>,
    allow_defer_unbuilt_workspace_imports: bool,
    visiting_qparse: &mut HashSet<PathBuf>,
) -> Result<()> {
    let canon_tf = tf.canonicalize().unwrap_or_else(|_| tf.to_path_buf());
    if !visiting_qparse.insert(canon_tf.clone()) {
        anyhow::bail!(
            "Soundness hygiene violation in `{}`: cyclic `--allow-macro-cmd` import dependency",
            tf.display()
        );
    }
    let res = (|| -> Result<()> {
        let resolve_paths = || -> Result<(PathBuf, PathBuf, String, String)> {
            if let Some(c) = cfg {
                if !c.lean_bin.as_os_str().is_empty() {
                    let (lp, ld) = match lean_path_opt {
                        Some(custom_lp) => {
                            let (_, def_ld) = try_build_lean_search_path(c, false)?;
                            (custom_lp.to_string(), def_ld)
                        }
                        None => try_build_lean_search_path(c, false)?,
                    };
                    return Ok((c.root_pkg.pkg_root.clone(), c.lean_bin.clone(), lp, ld));
                }
            }
            let work_dir = fallback_project_dir
                .or_else(|| tf.parent())
                .context("Missing project directory for `--allow-macro-cmd` parser gate")?
                .to_path_buf();
            let tc = lake_build::detect_toolchain(&work_dir);
            let (lean_bin, _, tc_lib_lean, tc_root_lib) =
                resolve_toolchain_compiler(&work_dir, &tc)?;
            let lp = match lean_path_opt {
                Some(custom_lp) if !custom_lp.is_empty() => {
                    format!("{custom_lp}:{}", tc_lib_lean.display())
                }
                _ => {
                    let remote_lp = lake_build::try_resolve_remote_lean_path(&work_dir, None)?;
                    if remote_lp.is_empty() {
                        tc_lib_lean.display().to_string()
                    } else {
                        format!("{remote_lp}:{}", tc_lib_lean.display())
                    }
                }
            };
            let ld = format!("{}:{}", tc_lib_lean.display(), tc_root_lib.display());
            Ok((work_dir, lean_bin, lp, ld))
        };

        let (work_dir, lean_bin, lp, ld) = resolve_paths()?;
        let tools = ToolchainExecutables::from_lean(&lean_bin)
            .context("Failed to resolve toolchain executables for `--allow-macro-cmd` parser gate")?;
        let mut boot_env = HashMap::new();
        tools.apply_env(&mut boot_env);
        boot_env.insert("LEAN_PATH".to_string(), lp.clone());
        boot_env.insert("LD_LIBRARY_PATH".to_string(), ld.clone());
        let strict_plugin = crate::zygote::ensure_poison_gate_plugin_at(
            &crate::shm_cache::cache_root(),
            &lean_bin,
            &boot_env,
            true,
        )
        .context("Failed to build `PoisonGatePlugin` for `--allow-macro-cmd` parser gate")?;

        let infer_src_root_for_target = |target: &Path| -> PathBuf {
            if let Some(c) = cfg {
                let canon_t = target.canonicalize().unwrap_or_else(|_| target.to_path_buf());
                for pkg in std::iter::once(&c.root_pkg).chain(c.dep_pkgs.iter()) {
                    let base = pkg.pkg_root.join(&pkg.src_dir);
                    let mut roots: Vec<PathBuf> = pkg
                        .libs
                        .iter()
                        .filter_map(|l| l.src_dir.as_ref().map(|d| base.join(d)))
                        .chain(
                            pkg.exes
                                .iter()
                                .filter_map(|e| e.src_dir.as_ref().map(|d| base.join(d))),
                        )
                        .collect();
                    roots.push(base);
                    for r in roots {
                        let canon_r = r.canonicalize().unwrap_or_else(|_| r.clone());
                        if canon_t.starts_with(&canon_r) {
                            return canon_r;
                        }
                    }
                }
            }
            let canon_w = work_dir.canonicalize().unwrap_or_else(|_| work_dir.clone());
            let canon_t = target.canonicalize().unwrap_or_else(|_| target.to_path_buf());
            if canon_t.starts_with(&canon_w) {
                canon_w
            } else {
                target.parent().unwrap_or(&work_dir).to_path_buf()
            }
        };

        let mut scratch_opt = None;
        let orig_root_dir = infer_src_root_for_target(tf);
        let (check_path, check_root_dir): (PathBuf, PathBuf) = if let Some(inline_s) = inline_opt {
            let scratch = crate::check::PrivateScratchDir::create(
                &crate::check::verified_private_temp_scratch_base()?,
                "turbo_qparse",
            )?;
            let canon_t = tf.canonicalize().unwrap_or_else(|_| tf.to_path_buf());
            let rel_path = canon_t
                .strip_prefix(&orig_root_dir)
                .ok()
                .filter(|r| !r.as_os_str().is_empty() && r.components().all(|c| matches!(c, std::path::Component::Normal(_))))
                .map(Path::to_path_buf)
                .unwrap_or_else(|| {
                    PathBuf::from(
                        tf.file_name()
                            .unwrap_or_else(|| std::ffi::OsStr::new("InlineQuotedMacroProbe.lean")),
                    )
                });
            let p = scratch.path.join(&rel_path);
            if let Some(parent) = p.parent() {
                fs::create_dir_all(parent)?;
            }
            crate::check::create_readonly_private_file(&p, inline_s.as_bytes())?;
            let root = scratch.path.clone();
            scratch_opt = Some(scratch);
            (p, root)
        } else {
            (tf.to_path_buf(), orig_root_dir)
        };

        let run_gate_once = |cur_lp: &str, cur_ld: &str| -> Result<std::process::Output> {
            let mut gate_cmd = Command::new(&lean_bin);
            gate_cmd
                .current_dir(&work_dir)
                .env("PATH", verifier_path(&lean_bin))
                .env("LEAN", &lean_bin)
                .env("LEAN_PATH", cur_lp)
                .env("LD_LIBRARY_PATH", cur_ld)
                .arg(format!("--plugin={}", strict_plugin.display()))
                .arg("-Ddebug.skipKernelTC=false")
                .arg("-R")
                .arg(&check_root_dir)
                .arg(&check_path);
            crate::zygote::run_lean_command(&mut gate_cmd, Some(60_000))
                .context("Failed to execute stock-`lean` `--plugin` parser gate")
        };

        let gate_res = (|| -> Result<()> {
            let gate_out = run_gate_once(&lp, &ld)?;
            if gate_out.status.success() {
                return Ok(());
            }
            let lp_dirs_initial: Vec<PathBuf> = std::env::split_paths(&lp).collect();
            let has_missing_import_olean = !imports.is_empty()
                && imports
                    .iter()
                    .any(|imp| resolve_olean_along_search_dirs(&lp_dirs_initial, imp).is_none());
            if !has_missing_import_olean {
                anyhow::bail!(
                    "Soundness hygiene violation in `{}`: {}{}",
                    tf.display(),
                    String::from_utf8_lossy(&gate_out.stdout),
                    String::from_utf8_lossy(&gate_out.stderr)
                );
            }
            // At least one header import lacks a built `.olean` on `LEAN_PATH`:
            if allow_defer_unbuilt_workspace_imports {
                // Only `module_builder` DAG planning (`dag.rs`) sets this flag because every DAG
                // node subsequently runs `build_module_compile_command_with_priority` with strict
                // `exit 0` check once upstream DAG `.olean`s compile. Still require at least one
                // header import to resolve to a real local/dep module so bogus imports fail closed.
                let has_local_import = !imports.is_empty()
                    && imports.iter().any(|imp| {
                        resolve_module_source_for_macro_triggers(
                            cfg,
                            Some(&work_dir),
                            search_dirs,
                            tc_lib,
                            tc_gh,
                            imp,
                        )
                        .is_some()
                    });
                if has_local_import {
                    return Ok(());
                }
                anyhow::bail!(
                    "Soundness hygiene violation in `{}`: {}{}",
                    tf.display(),
                    String::from_utf8_lossy(&gate_out.stdout),
                    String::from_utf8_lossy(&gate_out.stderr)
                );
            }

            if imports.is_empty() {
                anyhow::bail!(
                    "Soundness hygiene violation in `{}`: {}{}",
                    tf.display(),
                    String::from_utf8_lossy(&gate_out.stdout),
                    String::from_utf8_lossy(&gate_out.stderr)
                );
            }
            // Verify every local upstream import source first (Layer 1 + Layer 2) before Lake
            // builds its `.olean`, then build ONLY missing upstream `.olean`s and re-run Layer 2
            // requiring `exit 0` before `tf` itself is ever compiled!
            for imp in imports {
                if let Some((imp_src, is_pinned)) = resolve_module_source_for_macro_triggers(
                    cfg,
                    Some(&work_dir),
                    search_dirs,
                    tc_lib,
                    tc_gh,
                    imp,
                ) {
                    if !is_pinned {
                        reject_imported_macro_trigger_invocations_inner(
                            cfg,
                            Some(&work_dir),
                            std::slice::from_ref(&imp_src),
                            None,
                            lean_path_opt,
                            false,
                            visiting_qparse,
                        )?;
                    }
                }
            }
            let lp_dirs: Vec<PathBuf> = std::env::split_paths(&lp).collect();
            let missing_olean_targets: Vec<String> = imports
                .iter()
                .filter(|imp| resolve_olean_along_search_dirs(&lp_dirs, imp).is_none())
                .map(|imp| format!("+{imp}:olean"))
                .collect();
            if missing_olean_targets.is_empty() {
                anyhow::bail!(
                    "Soundness hygiene violation in `{}`: {}{}",
                    tf.display(),
                    String::from_utf8_lossy(&gate_out.stdout),
                    String::from_utf8_lossy(&gate_out.stderr)
                );
            }
            if let Some(c) = cfg { ensure_lake_may_load_workspace(c)?; }
            let prebuild_out = Command::new(&tools.lake)
                .env("PATH", tools.lake_build_path(&work_dir))
                .env("LEAN", &tools.lean)
                .env("LAKE", &tools.lake)
                .env("LEANC", &tools.leanc)
                .arg("build")
                .args(&missing_olean_targets)
                .current_dir(&work_dir)
                .output()
                .with_context(|| {
                    format!(
                        "Failed to prebuild upstream imports {:?} for `--allow-macro-cmd` parser gate on `{}`",
                        missing_olean_targets,
                        tf.display()
                    )
                })?;
            if !prebuild_out.status.success() {
                anyhow::bail!(
                    "Failed to build upstream imports {:?} before `--allow-macro-cmd` parser gate on `{}`: {}{}",
                    missing_olean_targets,
                    tf.display(),
                    String::from_utf8_lossy(&prebuild_out.stdout),
                    String::from_utf8_lossy(&prebuild_out.stderr)
                );
            }
            let (_, _, refreshed_lp, refreshed_ld) = resolve_paths()?;
            let gate_out2 = run_gate_once(&refreshed_lp, &refreshed_ld)?;
            if !gate_out2.status.success() {
                anyhow::bail!(
                    "Soundness hygiene violation in `{}`: {}{}",
                    tf.display(),
                    String::from_utf8_lossy(&gate_out2.stdout),
                    String::from_utf8_lossy(&gate_out2.stderr)
                );
            }
            Ok(())
        })();

        if let Some(scratch) = scratch_opt {
            let _ = scratch.remove();
        }
        gate_res
    })();
    visiting_qparse.remove(&canon_tf);
    res
}

pub(crate) fn reject_imported_macro_trigger_invocations_with_cfg(
    cfg: Option<&ProjectConfig>,
    target_files: &[PathBuf],
    inline_first_src: Option<&str>,
    lean_path_opt: Option<&str>,
) -> Result<()> {
    reject_imported_macro_trigger_invocations_with_cfg_opts(
        cfg,
        cfg.map(|c| c.root_pkg.pkg_root.as_path()),
        target_files,
        inline_first_src,
        lean_path_opt,
        false,
    )
}

pub(crate) fn reject_imported_macro_trigger_invocations_with_cfg_opts(
    cfg: Option<&ProjectConfig>,
    fallback_project_dir: Option<&Path>,
    target_files: &[PathBuf],
    inline_first_src: Option<&str>,
    lean_path_opt: Option<&str>,
    allow_defer_unbuilt_workspace_imports: bool,
) -> Result<()> {
    let mut visiting_qparse = HashSet::new();
    reject_imported_macro_trigger_invocations_inner(
        cfg,
        fallback_project_dir,
        target_files,
        inline_first_src,
        lean_path_opt,
        allow_defer_unbuilt_workspace_imports,
        &mut visiting_qparse,
    )
}

fn reject_imported_macro_trigger_invocations_inner(
    cfg: Option<&ProjectConfig>,
    fallback_project_dir: Option<&Path>,
    target_files: &[PathBuf],
    inline_first_src: Option<&str>,
    lean_path_opt: Option<&str>,
    allow_defer_unbuilt_workspace_imports: bool,
    visiting_qparse: &mut HashSet<PathBuf>,
) -> Result<()> {
    if target_files.is_empty() {
        return Ok(());
    }
    let tc_lib = cfg.map(|c| c.toolchain_lib_lean.as_path());
    let tc_gh = cfg.map(|c| c.lean_githash.as_str());
    let search_dirs: Vec<PathBuf> = lean_path_opt
        .map(|lp| std::env::split_paths(lp).collect())
        .unwrap_or_default();
    let mut memo: HashMap<String, std::sync::Arc<UpstreamMacroHazardSummary>> = HashMap::new();
    let mut visiting: HashSet<String> = HashSet::new();
    let allow_macro_cmd = crate::splitter::allow_macro_cmd_enabled();
    let mut pending_layer2: Vec<(usize, Vec<String>)> = Vec::new();

    for (idx, tf) in target_files.iter().enumerate() {
        let inline_opt = if idx == 0 { inline_first_src } else { None };
        // Pinning only affects the opt-in quoted-command checks below. Keep the
        // stat-bound analysis lookup and upstream trigger checks for every target.
        let is_target_git_pinned = allow_macro_cmd && cfg.is_some_and(|c| {
            if c.dep_pkgs.is_empty() { return false; }
            tf.canonicalize().ok().is_some_and(|canon_tf| {
                c.dep_pkgs.iter().any(|dp| {
                    dp.pkg_root.canonicalize().ok().is_some_and(|canon_dp| {
                        canon_tf.starts_with(&canon_dp)
                            && pkg_root_is_clean_git_pinned_dep(c, &canon_dp)
                    })
                })
            })
        });
        let (imports, target_has_quoted_cmd): (Vec<String>, bool) = if let Some(s) = inline_opt {
            let hyg = splitter::audit_hygiene(&splitter::strip_lean_comments(s));
            if allow_macro_cmd && !is_target_git_pinned && hyg.effective_has_checking_weakening() {
                anyhow::bail!(
                    "Soundness hygiene violation in `{}`: {}",
                    tf.display(),
                    hyg.disallowed_items().join(", ")
                );
            }
            (
                parse_header_info(s).imports,
                hyg.has_quoted_checking_weakening_cmd,
            )
        } else if let Ok(an) = load_source_analysis_cached(tf) {
            if allow_macro_cmd
                && !is_target_git_pinned
                && an.hygiene.effective_has_checking_weakening()
            {
                anyhow::bail!(
                    "Soundness hygiene violation in `{}`: {}",
                    tf.display(),
                    an.hygiene.disallowed_items().join(", ")
                );
            }
            (
                an.header.imports.clone(),
                an.hygiene.has_quoted_checking_weakening_cmd,
            )
        } else if tf.exists() {
            let s = fs::read_to_string(tf).with_context(|| {
                format!("Failed to read `{}` for macro hygiene check", tf.display())
            })?;
            let hyg = splitter::audit_hygiene(&splitter::strip_lean_comments(&s));
            if allow_macro_cmd && !is_target_git_pinned && hyg.effective_has_checking_weakening() {
                anyhow::bail!(
                    "Soundness hygiene violation in `{}`: {}",
                    tf.display(),
                    hyg.disallowed_items().join(", ")
                );
            }
            (
                parse_header_info(&s).imports,
                hyg.has_quoted_checking_weakening_cmd,
            )
        } else {
            continue;
        };

        if !imports.is_empty() {
            let mut upstream = UpstreamMacroHazardSummary::default();
            for imp in &imports {
                let sub = collect_module_macro_triggers_dfs(
                    cfg,
                    fallback_project_dir,
                    &search_dirs,
                    tc_lib,
                    tc_gh,
                    imp,
                    &mut memo,
                    &mut visiting,
                )?;
                upstream.triggers.extend(sub.triggers.iter().cloned());
                upstream.has_delimiter_hazard |= sub.has_delimiter_hazard;
            }
            if upstream.has_delimiter_hazard && target_has_quoted_cmd {
                anyhow::bail!(
                    "Soundness hygiene violation in `{}`: macro-quoted checking-weakening command cannot be combined with upstream custom delimiter syntax",
                    tf.display()
                );
            }
            if !upstream.triggers.is_empty() {
                let owned_raw;
                let raw_src: &str = if let Some(s) = inline_opt {
                    s
                } else {
                    owned_raw = fs::read_to_string(tf).with_context(|| {
                        format!(
                            "Failed to read `{}` for cross-module macro hygiene check",
                            tf.display()
                        )
                    })?;
                    &owned_raw
                };
                let up_vec: Vec<String> = upstream.triggers.into_iter().collect();
                if let Some((ln, trig)) = splitter::find_macro_trigger_reference(raw_src, &up_vec) {
                    anyhow::bail!(
                        "Soundness hygiene violation in `{}` (L{}): invokes checking-weakening macro or helper `{trig}` imported from upstream module",
                        tf.display(),
                        ln
                    );
                }
            }
        }

        if allow_macro_cmd && !is_target_git_pinned && target_has_quoted_cmd {
            pending_layer2.push((idx, imports));
        }
    }

    for (idx, imports) in pending_layer2 {
        let tf = &target_files[idx];
        let inline_opt = if idx == 0 { inline_first_src } else { None };
        verify_target_quoted_macro_cmd_parse(
            cfg,
            fallback_project_dir,
            &search_dirs,
            tc_lib,
            tc_gh,
            tf,
            inline_opt,
            &imports,
            lean_path_opt,
            allow_defer_unbuilt_workspace_imports,
            visiting_qparse,
        )?;
    }
    Ok(())
}

pub(crate) fn reject_imported_macro_trigger_invocations(
    project_dir: &Path,
    target_files: &[PathBuf],
    inline_first_src: Option<&str>,
    lean_path_opt: Option<&str>,
) -> Result<()> {
    if target_files.is_empty() {
        return Ok(());
    }
    let cfg = resolve_project_config(project_dir).ok();
    reject_imported_macro_trigger_invocations_with_cfg_opts(
        cfg.as_ref(),
        Some(project_dir),
        target_files,
        inline_first_src,
        lean_path_opt,
        false,
    )
}

pub(crate) fn ensure_imported_oleans_replayed(
    store: &TurboStore,
    canon_dir: &Path,
    target_files: &[PathBuf],
) -> Result<usize> {
    ensure_imported_oleans_replayed_with_options(store, canon_dir, target_files, false)
}

pub(crate) fn ensure_imported_oleans_replayed_with_options(
    store: &TurboStore,
    canon_dir: &Path,
    target_files: &[PathBuf],
    allow_sorry: bool,
) -> Result<usize> {
    let mut allowed = splitter::allowed_axioms();
    if allow_sorry && !allowed.iter().any(|a| a == "sorryAx") {
        allowed.push("sorryAx".to_string());
    }
    ensure_imported_oleans_replayed_with_roots_and_axioms(
        store,
        canon_dir,
        target_files,
        &[],
        &allowed,
    )
}

pub(crate) fn ensure_imported_oleans_replayed_with_roots(
    store: &TurboStore,
    canon_dir: &Path,
    target_files: &[PathBuf],
    root_modules: &[String],
) -> Result<usize> {
    ensure_imported_oleans_replayed_with_roots_and_axioms(
        store,
        canon_dir,
        target_files,
        root_modules,
        &splitter::allowed_axioms(),
    )
}

pub(crate) fn ensure_imported_oleans_replayed_with_roots_and_axioms(
    store: &TurboStore,
    canon_dir: &Path,
    target_files: &[PathBuf],
    root_modules: &[String],
    allowed_axioms: &[String],
) -> Result<usize> {
    let mut worklist: Vec<String> = target_files
        .iter()
        .filter_map(|f| {
            load_source_analysis_cached(f)
                .ok()
                .map(|a| a.header.imports.clone())
                .or_else(|| {
                    crate::lake_build::read_source_text_blake3_and_header_cached(f)
                        .map(|(_, _, h)| h.imports)
                })
                .or_else(|| fs::read_to_string(f).ok().map(|s| parse_header_info(&s).imports))
        })
        .flatten()
        .chain(root_modules.iter().cloned())
        .collect();
    ensure_caller_lean_path_utf8()?;
    if worklist.is_empty() {
        return Ok(0);
    }
    let cfg = resolve_project_config(canon_dir);
    let tc_lib = cfg.as_ref().map(|c| c.toolchain_lib_lean.clone()).ok();
    let tc_gh = cfg.as_ref().map(|c| c.lean_githash.clone()).ok();
    let lean_path = match &cfg {
        Ok(c) => try_build_lean_search_path(c, false)?.0,
        Err(_) => lake_build::try_resolve_remote_lean_path(canon_dir, None)?,
    };
    reject_imported_macro_trigger_invocations_with_cfg(
        cfg.as_ref().ok(),
        target_files,
        None,
        Some(&lean_path),
    )?;
    let mut dirs = olean_search_dirs(&lean_path, tc_lib.as_deref().unwrap_or(Path::new("")));
    dirs.retain(|d| !d.as_os_str().is_empty());
    let mut seen = HashSet::new();
    let mut imported: Vec<(String, PathBuf)> = Vec::new();
    let mut toolchain_imported: Vec<(String, PathBuf)> = Vec::new();
    let mut imported_names: HashSet<String> = worklist[..worklist.len().saturating_sub(root_modules.len())]
        .iter()
        .cloned()
        .collect();
    let root_set: HashSet<&str> = root_modules.iter().map(String::as_str).collect();
    while let Some(m) = worklist.pop() {
        if !seen.insert(m.clone()) {
            continue;
        }
        if let Ok(ref c) = cfg {
            let allow_top_exe = !imported_names.contains(&m)
                && root_set.contains(m.as_str())
                && resolve_module_in_package(&c.root_pkg, true, &m).is_some();
            if !allow_top_exe
                && resolve_importable_module_in_package(&c.root_pkg, true, &m).is_none()
                && matches!(resolve_import_site(c, &m), ImportSite::Unresolved)
                && resolve_standalone_root_pkg_source(c, &m).is_none()
                && (resolve_module_in_package(&c.root_pkg, true, &m).is_some()
                    || root_lib_shadows(c, &m).is_some()
                    || earlier_pkg_lib_shadows(c, None, &m).is_some())
            {
                anyhow::bail!("unidentified or shadowed prebuilt module {m}");
            }
        }
        let Some(path) = resolve_olean_along_search_dirs(&dirs, &m) else {
            continue;
        };
        if let Some(ref t) = tc_lib {
            if is_verified_toolchain_olean_file(t, tc_gh.as_deref(), &path) {
                toolchain_imported.push((m, path));
                continue;
            }
        }
        let (imps, _) = read_olean_binary_imports_cached(&path).with_context(|| {
            format!(
                "Failed to parse binary `.olean` header of imported `{m}` (`{}`): fail-closed",
                path.display()
            )
        })?;
        for imp in imps {
            imported_names.insert(imp.module.clone());
            worklist.push(imp.module);
        }
        imported.push((m, path));
    }
    if imported.is_empty() {
        return Ok(0);
    }
    let cfg = cfg.context(
        "Cannot kernel-replay imported `.olean`s without a resolvable project configuration: fail-closed",
    )?;
    let mut pending_audit = Vec::new();
    let mut pending_replay = Vec::new();
    let (replay_lp, _) = try_build_lean_search_path(&cfg, false)?;
    let mut replay_batch = ReplayLookupBatchCache::new(store, &cfg, &replay_lp);
    replay_batch.set_batch_read_only(true);
    let mut cone = Vec::with_capacity(imported.len());
    for (m, path) in imported {
        let allow_top_exe = !imported_names.contains(&m) && root_set.contains(m.as_str());
        if !allow_top_exe
            && resolve_importable_module_in_package(&cfg.root_pkg, true, &m).is_none()
            && resolve_module_in_package(&cfg.root_pkg, true, &m).is_some()
        {
            anyhow::bail!("unidentified or shadowed prebuilt module {m}");
        }
        let needs_audit =
            verify_package_module_source_hygiene(&cfg, &m, &path, allowed_axioms, allow_top_exe, false)?;
        cone.push((m, path, needs_audit));
    }
    // One row for the whole cone replaces thousands of per-module authority lookups (each
    // re-deriving its closure's environment digest) once they have all succeeded.
    let verified_cone =
        replay_batch.import_cone_digest(&cfg, allowed_axioms, &cone, &toolchain_imported);
    if let Some((key, digest)) = &verified_cone {
        if store.has_verified_import_cone(key, digest, &cfg.lean_githash) {
            return Ok(0);
        }
    }
    for (m, path, needs_audit) in &cone {
        if *needs_audit {
            if !replay_batch.is_audited_in_store(store, &cfg, &replay_lp, m, path) {
                pending_audit.push(m.clone());
            }
        } else if !replay_batch.is_replayed_in_store(store, &cfg, &replay_lp, m, path) {
            pending_replay.push(m.clone());
        }
    }
    if pending_audit.is_empty() && pending_replay.is_empty() {
        if let Some((key, digest)) = &verified_cone {
            // Best effort: without the row the next check only repeats these lookups.
            let _ = store.record_verified_import_cone(key, digest, &cfg.lean_githash);
        }
    }
    if !pending_audit.is_empty() {
        let allow_sorry_axiom = allowed_axioms.iter().any(|a| a == "sorryAx");
        crate::zygote::audit_compiled_modules_with_zygote_options(
            store,
            &cfg,
            &pending_audit,
            &replay_lp,
            &[],
            false,
            allow_sorry_axiom,
        )
        .context("Imported `.olean` failed in-kernel soundness & replay audit")?;
    }
    if !pending_replay.is_empty() {
        crate::zygote::kernel_replay_modules_with_zygote(store, &cfg, &pending_replay, &replay_lp)
            .context("Imported `.olean` failed independent kernel replay")?;
    }
    Ok(pending_audit.len() + pending_replay.len())
}

pub(crate) fn node_is_git_pinned_manifest_package(cfg: &ProjectConfig, node: &ModuleNode) -> bool {
    is_clean_git_pinned_pkg(
        cfg,
        node.is_root_pkg,
        &node.pkg_name,
        &node.pkg_base_name,
        &node.pkg_root,
    )
}

pub(crate) fn node_source_has_disallowed_elab_host_effects(
    cfg: &ProjectConfig,
    node: &ModuleNode,
    src_raw: &str,
) -> bool {
    source_has_disallowed_elab_host_effects_for_module(
        cfg,
        &node.pkg_root,
        node.is_root_pkg,
        !node.is_root_pkg && node_is_git_pinned_manifest_package(cfg, node),
        &node.module_name,
        &node.src_path,
        src_raw,
    )
}

/// Judged on exactly the bytes the DAG keyed (`node.src_blake3`): a source rewritten after the
/// DAG was built fails closed instead of being classified on other text (#775).
fn node_source_has_disallowed_elab_host_effects_cached(
    cfg: &ProjectConfig,
    node: &ModuleNode,
) -> bool {
    load_source_analysis_cached(&node.src_path)
        .ok()
        .map(|an| {
            blake3::Hash::from(an.blake3).to_hex().as_str() != node.src_blake3
                || node_source_has_disallowed_elab_host_effects_from_analysis(cfg, node, &an)
        })
        .unwrap_or_else(|| {
            fs::read_to_string(&node.src_path)
                .map(|s| {
                    blake3::hash(s.as_bytes()).to_hex().as_str() != node.src_blake3
                        || node_source_has_disallowed_elab_host_effects(cfg, node, &s)
                })
                .unwrap_or(true)
        })
}

/// Fast-local builds (#769) also never reuse a `[hygiene] test_modules` module, waived or not.
pub(super) fn node_cache_excluded_for_mode(
    cfg: &ProjectConfig,
    node: &ModuleNode,
    kernel_audit: bool,
) -> bool {
    node_source_has_disallowed_elab_host_effects_cached(cfg, node)
        || (!kernel_audit && splitter::hygiene_test_module(&node.module_name) && { census_cause(&node.module_name, "test_or_waiver"); true })
}

pub(super) fn compute_tainted_elab_host_effect_modules(
    cfg: &ProjectConfig,
    dag: &ModuleDag,
) -> HashSet<String> {
    compute_cache_exclusions(cfg, dag, true)
}

/// Host-effect taint for same-run seeding of a closed-DAG disposable snapshot
/// (`seed_verified_fresh_modules_into_disposable_snapshot_with_diag`) only; never a cache
/// authority. Two bits per module, in topological order:
/// - *binding*: only defines a host reader (`self_refusal_reason_mask` is exactly
///   `LR_LOCAL_HOST_BINDING`), or imports such a module. Nothing read the host while its `.olean`
///   was elaborated, so byte-identical sources in the same run may reuse it.
/// - *tainted* (returned): elaboration may have executed a host effect. Every other refusal of
///   [`compute_cache_exclusions`], a refused external provenance, an importer of a binding that may
///   invoke it (or whose analysis is unavailable or stale), and every descendant of these.
pub(super) fn compute_executed_elab_host_effect_modules(
    cfg: &ProjectConfig,
    dag: &ModuleDag,
) -> HashSet<String> {
    let mut ext_memo: HashMap<&Path, bool> = HashMap::new();
    let mut binding: HashSet<&str> = HashSet::new();
    let mut tainted: HashSet<String> = HashSet::new();
    for mod_name in &dag.topological_order {
        let Some(node) = dag.nodes.get(mod_name) else {
            tainted.insert(mod_name.clone());
            continue;
        };
        let refused = node_source_has_disallowed_elab_host_effects_cached(cfg, node);
        let self_binding = refused && self_refusal_reason_mask(cfg, node) == LR_LOCAL_HOST_BINDING;
        let dep_binding = node
            .direct_dag_deps
            .iter()
            .any(|d| binding.contains(d.as_str()));
        let may_invoke = || {
            load_source_analysis_cached(&node.src_path)
                .ok()
                .filter(|an| blake3::Hash::from(an.blake3).to_hex().as_str() == node.src_blake3)
                .is_none_or(|an| an.may_invoke_imported_host_reader)
        };
        if (refused && !self_binding)
            || node.direct_dag_deps.iter().any(|d| tainted.contains(d))
            || node.external_olean_deps.iter().any(|(_, p)| {
                *ext_memo.entry(p.as_path()).or_insert_with(|| {
                    ext_cache_eligibility(cfg, true, p) != CacheEligibility::Normal
                })
            })
            || (dep_binding && may_invoke())
        {
            tainted.insert(mod_name.clone());
        } else if self_binding || dep_binding {
            binding.insert(mod_name.as_str());
        }
    }
    tainted
}

/// Modules whose artifacts must never be reused or published, with every importer: host-effect
/// taint under `kernel_audit`, plus [`node_cache_excluded_for_mode`]'s fast-local exclusions.
/// Census-only: an importer of policy-only taint (unallowlisted `@[csimp]`/`@[implemented_by]`,
/// no hard cause anywhere upstream) records `dep_policy`; any hard-tainted upstream records
/// `dep_hard`. The `tainted` set itself is census-independent.
pub(crate) fn compute_cache_exclusions(
    cfg: &ProjectConfig,
    dag: &ModuleDag,
    kernel_audit: bool,
) -> HashSet<String> {
    let mut ext_tainted_memo: HashMap<PathBuf, bool> = HashMap::new();
    let mut ext_hard_memo: HashMap<PathBuf, bool> = HashMap::new();
    let mut tainted: HashSet<String> = HashSet::new();
    let mut hard_tainted: HashSet<String> = HashSet::new();
    for mod_name in &dag.topological_order {
        let Some(node) = dag.nodes.get(mod_name) else {
            continue;
        };
        let self_tainted = node_cache_excluded_for_mode(cfg, node, kernel_audit);
        let dag_dep_tainted = node.direct_dag_deps.iter().any(|d| tainted.contains(d));
        let dag_dep_hard = node.direct_dag_deps.iter().any(|d| hard_tainted.contains(d));
        let ext_dep_tainted = node.external_olean_deps.iter().any(|(_, olean_path)| {
            *ext_tainted_memo
                .entry(olean_path.clone())
                .or_insert_with(|| {
                    resolve_source_spec_for_prebuilt_olean(cfg, olean_path).is_some_and(|spec| {
                        if !kernel_audit && splitter::hygiene_test_module(&spec.module_name) {
                            ext_hard_memo.insert(olean_path.clone(), true);
                            return true;
                        }
                        let refused = load_source_analysis_cached(&spec.src_path)
                            .ok()
                            .map(|an| {
                                spec_source_has_disallowed_elab_host_effects_from_analysis(
                                    cfg, &spec, &an,
                                )
                            })
                            .unwrap_or_else(|| {
                                fs::read_to_string(&spec.src_path)
                                    .map(|s| {
                                        spec_source_has_disallowed_elab_host_effects(cfg, &spec, &s)
                                    })
                                    .unwrap_or(true)
                            });
                        if refused && !census_causes_all_policy(&spec.module_name) { ext_hard_memo.insert(olean_path.clone(), true); }
                        refused
                    })
                })
        });
        let ext_dep_hard = node.external_olean_deps.iter().any(|(_, p)| ext_hard_memo.get(p).copied().unwrap_or(false));
        if self_tainted || dag_dep_tainted || ext_dep_tainted {
            if dag_dep_tainted || ext_dep_tainted {
                census_cause(mod_name, if dag_dep_hard || ext_dep_hard { "dep_hard" } else { "dep_policy" });
            }
            // Self-taint with only policy-tier causes stays out of the hard set, so its
            // importers inherit `dep_policy`, not `dep_hard`.
            if (self_tainted && !census_causes_all_policy(mod_name)) || dag_dep_hard || ext_dep_hard { hard_tainted.insert(mod_name.clone()); }
            tainted.insert(mod_name.clone());
        }
    }
    tainted
}

// ---- W1.5-WARM-B: exact 3-way cache eligibility (`Normal | LocalOnly | Never`). ----
// Diagnostics-adjacent classification that never changes a WARM-B hit decision: a `LocalOnly`
// module still compiles and is never restored until WARM-C activates local reuse (default deny).
// Every hard predicate below refuses exactly what the WARM-A taint walk refuses, so
// [`compute_cache_eligibility`]'s non-`Normal` set contains [`compute_cache_exclusions`]'s set;
// the only additions are `Never` verdicts for unresolvable external `.olean` provenance (unknown
// inputs the taint walk cannot see). The split names *why* a module is excluded and which
// exclusions are sole policy decisions.

/// Eligible for the ordinary v8-key module cache (unchanged behavior) / solely an unallowlisted
/// `@[csimp]`/`@[implemented_by]` policy refusal (trusted-workspace fast-local / explicit
/// `local_unaudited`, non-test root package) or inherited from a `LocalOnly` upstream — still
/// compiled in WARM-B — / any hard refusal (extern/unsafe IO, `#eval`/`run_cmd`/initializers, host
/// reads, untracked includes, test/negative-control/waived modules, unknown inputs) or inherited
/// from a `Never` upstream (unknown ⇒ `Never`). The payload carries the reason bits from
/// `self_refusal_reason_mask` (`freshness.rs`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CacheEligibility { Normal, LocalOnly(u64), Never(u64) }

/// Solely a policy refusal: at least one policy bit and no hard bit.
fn mask_is_policy_only(m: u64) -> bool { m & !LR_POLICY_MASK == 0 && m & LR_POLICY_MASK != 0 }

/// `Never > LocalOnly > Normal` merge of one dependency edge into the accumulator.
fn merge_dep_eligibility(e: CacheEligibility, mask: &mut u64, level: &mut u8) {
    match e {
        CacheEligibility::Never(m) => { *level = 2; *mask |= LR_DEP_HARD | m; } CacheEligibility::LocalOnly(m) => { *level = (*level).max(1); *mask |= LR_DEP_POLICY | m; }
        CacheEligibility::Normal => {}
    }
}

/// External-edge eligibility for one prebuilt `.olean` provenance: a refused provenance is always
/// `Never` (external evidence is never a root-package policy admission), a fast-local
/// `hygiene_test_module` provenance is hard, and an unresolved provenance is `Never` too —
/// `.olean` bytes that cannot be tied to analysed source are an unknown input (never `Normal`).
/// The resolved predicates mirror the taint walk, re-derived census-independently.
pub(super) fn ext_cache_eligibility(cfg: &ProjectConfig, kernel_audit: bool, olean_path: &Path) -> CacheEligibility {
    let Some(spec) = resolve_source_spec_for_prebuilt_olean(cfg, olean_path) else {
        return if kernel_audit { CacheEligibility::Normal } else { CacheEligibility::Never(LR_UNKNOWN_INPUT) };
    };
    if !kernel_audit && splitter::hygiene_test_module(&spec.module_name) { return CacheEligibility::Never(LR_TEST_OR_WAIVER); }
    let refused = load_source_analysis_cached(&spec.src_path).ok()
        .map(|an| spec_source_has_disallowed_elab_host_effects_from_analysis(cfg, &spec, &an))
        .unwrap_or_else(|| fs::read_to_string(&spec.src_path).map(|s| spec_source_has_disallowed_elab_host_effects(cfg, &spec, &s)).unwrap_or(true));
    if refused { CacheEligibility::Never(LR_DEP_HARD) } else { CacheEligibility::Normal }
}

/// Exact 3-way eligibility per module, propagated `Never > LocalOnly > Normal` over every DAG and
/// external edge in topological order. Only non-`Normal` modules get entries; absence means
/// `Normal`. The refinement contains the WARM-A taint walk's excluded set (every hard predicate is
/// re-derived from the same frozen analyses), which keeps the W1.5-WARM-A census attribution in
/// [`compute_cache_exclusions`] bit-identical; the sole additions are `Never` verdicts for
/// unresolvable external provenance. This walk records no census causes of its own beyond that
/// walk's (deduplicated).
pub(crate) fn compute_cache_eligibility(cfg: &ProjectConfig, dag: &ModuleDag, kernel_audit: bool) -> HashMap<String, CacheEligibility> {
    let tainted = compute_cache_exclusions(cfg, dag, kernel_audit);
    let mut ext_memo: HashMap<PathBuf, CacheEligibility> = HashMap::new(); let mut elig: HashMap<String, CacheEligibility> = HashMap::new();
    for mod_name in &dag.topological_order {
        let Some(node) = dag.nodes.get(mod_name) else { continue };
        let (mut mask, mut level) = (0u64, 0u8); // level: 2 = Never, 1 = LocalOnly, 0 = Normal.
        if tainted.contains(mod_name) && node_cache_excluded_for_mode(cfg, node, kernel_audit) {
            mask = self_refusal_reason_mask(cfg, node);
            // Allow all 5 `LR_POLICY_MASK` bits (`csimp`, `implemented_by`, `LR_LOCAL_HOST_BINDING`,
            // `LR_POLICY_LCPROOF`, `LR_POLICY_UNSAFE_CAST`) for in-workspace packages (root +
            // workspace-contained `dep_pkgs`, rejecting out-of-tree path deps) strictly in trusted
            // fast-local mode (`!kernel_audit && !cfg.is_untrusted`).
            let in_ws_pkg = !cfg.is_untrusted
                && canonicalize_dir_cached(&cfg.root_pkg.pkg_root).is_some_and(|root_canon| {
                    canonicalize_dir_cached(&node.pkg_root).is_some_and(|pr| {
                        pr.starts_with(&root_canon)
                            && std::iter::once(&cfg.root_pkg).chain(cfg.dep_pkgs.iter())
                                .any(|pkg| canonicalize_dir_cached(&pkg.pkg_root).is_some_and(|r| r == pr))
                    })
                });
            level = if !kernel_audit && in_ws_pkg && mask_is_policy_only(mask) { 1 } else { 2 };
        }
        let mut can_invoke_memo: Option<bool> = None;
        for d in &node.direct_dag_deps {
            if let Some(&e) = elig.get(d) {
                match e {
                    // V3-WARM-9MODS + V3-LOCAL-POLICY-CLEAN: if an upstream `LocalOnly` module
                    // exports a host reader (`LR_LOCAL_HOST_BINDING`) or binding-only `unsafeCast`
                    // definition (`LR_POLICY_UNSAFE_CAST`), any importer that may invoke it during
                    // its own elaboration (any elab trigger, `#<ident>` command, or unsafe IO — or
                    // unreadable/mismatched analysis, fail closed) escalates to hard `Never`.
                    // Pure erased `Prop` `lcProof` (`LR_POLICY_LCPROOF`) has no runtime/host effect
                    // and propagates as normal `LocalOnly`.
                    CacheEligibility::LocalOnly(dep_mask) if (dep_mask & (LR_LOCAL_HOST_BINDING | LR_POLICY_UNSAFE_CAST)) != 0 => {
                        let can_invoke = *can_invoke_memo.get_or_insert_with(|| {
                            load_source_analysis_cached(&node.src_path).ok()
                                .filter(|an| blake3::Hash::from(an.blake3).to_hex().as_str() == node.src_blake3)
                                .is_none_or(|an| an.may_invoke_imported_host_reader)
                        });
                        if can_invoke {
                            level = 2;
                            mask |= LR_DEP_HARD | if (dep_mask & LR_LOCAL_HOST_BINDING) != 0 { LR_HOST_READ } else { LR_ELAB_EFFECT };
                        } else {
                            merge_dep_eligibility(e, &mut mask, &mut level);
                        }
                    }
                    _ => merge_dep_eligibility(e, &mut mask, &mut level),
                }
            }
        }
        for (_, p) in &node.external_olean_deps {
            merge_dep_eligibility(*ext_memo.entry(p.clone()).or_insert_with(|| ext_cache_eligibility(cfg, kernel_audit, p)), &mut mask, &mut level);
        }
        if level > 0 { elig.insert(mod_name.clone(), if level == 2 { CacheEligibility::Never(mask) } else { CacheEligibility::LocalOnly(mask) }); }
    }
    elig
}

/// W1.5-WARM-C: the `LR_*` reason mask of the one reuse-eligible `LocalOnly` verdict for
/// `mod_name`, or `None` when the module is `Normal`/absent or `Never` — only `LocalOnly` modules
/// may take the `local-policy-v1` lookup/publication path, never `Normal` (raw v8 keys) or `Never`.
pub(crate) fn local_reuse_mask(eligibility: &HashMap<String, CacheEligibility>, mod_name: &str) -> Option<u64> {
    match eligibility.get(mod_name) {
        Some(CacheEligibility::LocalOnly(mask)) => Some(*mask),
        _ => None,
    }
}

#[derive(Deserialize)]
pub(super) struct WorkerZygoteAuditReply {
    pub(super) ok: bool,
    #[serde(default)]
    pub(super) audited: Option<Vec<String>>,
    #[serde(default)]
    pub(super) violations: Vec<String>,
    #[serde(default)]
    pub(super) csimp_entries: Vec<(String, String, String)>,
    #[serde(default)]
    pub(super) module_csimp: BTreeMap<String, Vec<String>>,
}

#[allow(dead_code)]
pub(super) fn parse_worker_audit_reply(
    out: &std::process::Output,
    mod_names: &[String],
) -> Result<()> {
    parse_worker_audit_reply_with_csimp(out, mod_names).map(|_| ())
}

pub(super) fn parse_worker_audit_reply_with_csimp(
    out: &std::process::Output,
    mod_names: &[String],
) -> Result<BTreeMap<String, Vec<String>>> {
    let stdout_str = String::from_utf8_lossy(&out.stdout);
    let stderr_str = String::from_utf8_lossy(&out.stderr);
    let json_line = stdout_str
        .lines()
        .rev()
        .map(str::trim)
        .find(|l| l.starts_with('{') && l.ends_with('}'))
        .unwrap_or("");
    let parsed: Option<WorkerZygoteAuditReply> = serde_json::from_str(json_line).ok();
    match parsed {
        Some(mut reply)
            if out.status.success()
                && reply.ok
                && reply.violations.is_empty()
                && reply.audited.as_deref() == Some(mod_names) =>
        {
            crate::zygote::check_module_diagnostics(
                &stdout_str,
                &stderr_str,
                Some(json_line),
                mod_names,
            )?;
            // Backwards-compatible fallback if an older stub worker emitted only `csimp_entries`
            // without `module_csimp` for a single module.
            if reply.module_csimp.is_empty() && !reply.csimp_entries.is_empty() && mod_names.len() == 1 {
                let toks: Vec<String> = reply
                    .csimp_entries
                    .into_iter()
                    .map(|(thm, from, to)| format!("global:{from}->{to}:{thm}"))
                    .collect();
                reply.module_csimp.insert(mod_names[0].clone(), toks);
            }
            Ok(reply.module_csimp)
        }
        Some(reply) => {
            let details = if reply.violations.is_empty() {
                format!(
                    "exit={} stdout={} stderr={}",
                    out.status,
                    stdout_str.trim(),
                    stderr_str.trim()
                )
            } else {
                reply.violations.join("\n")
            };
            anyhow::bail!(
                "In-kernel `.olean` soundness audit rejected compiled artifact(s) ({:?}):\n{}",
                mod_names,
                details
            );
        }
        None => {
            anyhow::bail!(
                "In-kernel `.olean` soundness auditor failed closed (exit={}, modules={:?}):\nstdout: {}\nstderr: {}",
                out.status,
                mod_names,
                stdout_str.trim(),
                stderr_str.trim()
            );
        }
    }
}

#[cfg(all(test, unix))]
#[test]
fn scheduler_audit_rejects_panicked_success() {
    use std::os::unix::process::ExitStatusExt;
    let modules = ["App.Main".to_string()];
    let mut out = std::process::Output {
        status: std::process::ExitStatus::from_raw(0),
        stdout: br#"{"ok":true,"audited":["App.Main"],"violations":[],"csimp_entries":[["PANIC at example","f","g"]],"csimp_admission":"9445c8e8ad83a353818b7224ea57b009e3777065ac9753f4efcb921c4916e3d6"}"#.to_vec(),
        stderr: Vec::new(),
    };
    let entries = parse_worker_audit_reply_with_csimp(&out, &modules).unwrap();
    assert_eq!(entries["App.Main"], ["global:f->g:PANIC at example"]);
    out.stderr = b"PANIC at Lean.EnvExtension.panicUnloggedWrite".to_vec();
    assert!(parse_worker_audit_reply_with_csimp(&out, &modules).is_err());
}

pub(super) fn scheduler_audit_batch_size() -> usize {
    std::env::var("TURBO_LEAN_AUDIT_BATCH_SIZE")
        .ok()
        .and_then(|s| s.trim().parse::<usize>().ok())
        .filter(|&v| v > 0)
        .unwrap_or(8)
}

/// Queue-depth-aware audit batch size: flushes smaller batches when the compile queue is
/// draining so downstream modules are unblocked promptly, and batches larger chunks when
/// compile workers are saturated to amortize closure snapshot materialization and union replay.
pub(crate) fn adaptive_scheduler_audit_batch_size(
    pending_audits: usize,
    ready_compiles: usize,
    in_flight_compiles: usize,
    compile_pool_size: usize,
    is_untrusted: bool,
) -> usize {
    if let Some(explicit) = std::env::var("TURBO_LEAN_AUDIT_BATCH_SIZE")
        .ok()
        .and_then(|s| s.trim().parse::<usize>().ok())
        .filter(|&v| v > 0)
    {
        return explicit;
    }
    if in_flight_compiles == 0 && ready_compiles == 0 {
        return pending_audits.max(1);
    }
    if ready_compiles == 0 && in_flight_compiles <= compile_pool_size / 2 {
        return pending_audits.clamp(1, 16);
    }
    if is_untrusted {
        8
    } else {
        // Trusted mode audits one wave per process. A large batch amortizes snapshot
        // materialization without splitting that process.
        128
    }
}

/// Exit information attached to the error of an `--audit-modules` chunk whose own
/// top-level run provably died under the per-worker memory cap: the chunk's whole
/// closure union was over the share. The scheduler keys its half-size retry on this
/// marker (a definite cap note that bubbled up from a nested bisection level carries no
/// marker, so it takes the per-module retry that keeps sibling passes), and uses the
/// carried status to clear the recorded child crash once the halves recover.
#[derive(Debug, Clone, Copy)]
pub(super) struct WholeChunkMemoryCapHit(pub(super) std::process::ExitStatus);

impl std::fmt::Display for WholeChunkMemoryCapHit {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "the whole audit chunk died under the per-worker memory cap (child exit: {})",
            self.0
        )
    }
}

/// Carries every failing audit child exit status a chunk's bisection left unforgiven,
/// on the error of a run that did not recover every module: the failing single and
/// each failing level push their own child's status on the way up (a clean exit is
/// never carried, so a 0-exit child whose reply failed validation keeps its real error
/// outermost). The scheduler withdraws all of the carried statuses once its per-module
/// retry proves every module, so no recovered crash — a nested level's or the chunk's
/// own — can mislabel a later unrelated failure's receipt. Attached only on the
/// ordinary-failure path; only a TOP-LEVEL provable cap death carries
/// [`WholeChunkMemoryCapHit`] instead — a nested level that dies under the cap
/// bisects, so its status rides this carrier like any other nested crash.
#[derive(Debug, Clone)]
pub(super) struct ChunkChildCrash(pub(super) Vec<std::process::ExitStatus>);

impl std::fmt::Display for ChunkChildCrash {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "audit chunk child run(s) failed (")?;
        for (i, st) in self.0.iter().enumerate() {
            if i > 0 {
                write!(f, ", ")?;
            }
            write!(f, "{st}")?;
        }
        write!(f, ") and bisection did not recover every module")
    }
}

/// Push a failing child's exit status onto the error's [`ChunkChildCrash`] carrier,
/// attaching one when the error does not carry one yet. A clean exit is never carried:
/// the crash ledger never recorded it, and the carrier's message must not displace the
/// real error's own text when a child exited 0 and only its reply failed validation.
fn carry_failed_chunk_child_status(
    mut e: anyhow::Error,
    status: Option<std::process::ExitStatus>,
) -> anyhow::Error {
    let Some(st) = status.filter(|st| !st.success()) else {
        return e;
    };
    if let Some(carrier) = e.downcast_mut::<ChunkChildCrash>() {
        carrier.0.push(st);
        return e;
    }
    e.context(ChunkChildCrash(vec![st]))
}

#[cfg_attr(not(test), allow(dead_code))]
#[allow(clippy::too_many_arguments)]
pub(super) fn run_audit_chunk_subprocess(
    store_root: &Path,
    cfg: &ProjectConfig,
    mod_names: &[String],
    lean_path_env: &str,
    extra_ro_binds: &[PathBuf],
    is_untrusted: bool,
    skip_child_replay: bool,
    pinned_dir_raw_fd: Option<i32>,
    per_worker_rlimit_mb: Option<u64>,
    strict_axioms: bool,
) -> Result<()> {
    run_audit_chunk_subprocess_with_csimp(
        store_root,
        cfg,
        mod_names,
        lean_path_env,
        extra_ro_binds,
        is_untrusted,
        skip_child_replay,
        pinned_dir_raw_fd,
        per_worker_rlimit_mb,
        strict_axioms,
    )
    .map(|_| ())
}

#[allow(clippy::too_many_arguments)]
pub(super) fn run_audit_chunk_subprocess_with_csimp(
    store_root: &Path,
    cfg: &ProjectConfig,
    mod_names: &[String],
    lean_path_env: &str,
    extra_ro_binds: &[PathBuf],
    is_untrusted: bool,
    skip_child_replay: bool,
    pinned_dir_raw_fd: Option<i32>,
    per_worker_rlimit_mb: Option<u64>,
    strict_axioms: bool,
) -> Result<BTreeMap<String, Vec<String>>> {
    run_audit_chunk_subprocess_inner(
        store_root,
        cfg,
        mod_names,
        lean_path_env,
        extra_ro_binds,
        is_untrusted,
        skip_child_replay,
        pinned_dir_raw_fd,
        per_worker_rlimit_mb,
        true,
        strict_axioms,
    )
}

/// W1 (PR-C2) sharded audit dispatch: one `turbo-zygote` parent exec per sealed batch,
/// importing the exact replayed batch once and CoW-forking `shards` hash-bucket children,
/// instead of one sibling exec per policy chunk. Purely an execution-shape change: the
/// replay frontier, duplicate checks and authority minting stay with the stock ladder.
#[derive(Debug, Clone, Copy)]
pub(super) struct AuditFanout {
    pub(super) shards: usize,
}

#[cfg(test)]
pub(crate) static AUDIT_FANOUT_TEST_FAULT: std::sync::OnceLock<std::sync::Mutex<Option<&'static str>>> =
    std::sync::OnceLock::new();

/// Admission for the sharded audit parent: opt-in (`TURBO_LEAN_AUDIT_ZYGOTE=1`, default
/// off), Linux POSIX fork build, trusted automatic batching (checked by the caller), pinned
/// FD, pre-replayed batch, empty custom-axiom allowlist, `2 ≤ chunks ≤ parallelism` and
/// budget for parent + children (`N = min(chunks, parallelism - 1)` keeps every slot under
/// the existing jobs/memory caps). Anything unsupported declines to the stock path.
pub(super) fn audit_fanout(
    pre_replayed: bool,
    chunks: usize,
    parallelism: usize,
    pinned: bool,
) -> Option<AuditFanout> {
    let opted_in = std::env::var("TURBO_LEAN_AUDIT_ZYGOTE").ok().as_deref() == Some("1");
    if !opted_in || cfg!(not(target_os = "linux")) || !pinned || !pre_replayed
        || !crate::splitter::extra_allowed_axiom_patterns().is_empty()
        || chunks < 2 || chunks > parallelism {
        return None;
    }
    let shards = chunks.min(parallelism.saturating_sub(1));
    (shards >= 2).then_some(AuditFanout { shards })
}

/// Build and run one `--audit-modules` worker exec. `None` is the stock worker; `Some(n)`
/// passes the internal `--audit-forks=n` flag and pins `TURBO_LEAN_STRICT_STANDARD_AXIOMS=1`
/// (the strict halves/singles inherit it by environment); `strict_axioms` pins the same
/// standard-only policy on fallback retries spawned with `audit_forks = None` after fanout
/// admission. Same path, binds, RLIMIT, process group and pinned-FD timeout as the stock exec.
#[allow(clippy::too_many_arguments)]
fn spawn_audit_worker(
    store_root: &Path,
    cfg: &ProjectConfig,
    mod_names: &[String],
    lean_path_env: &str,
    extra_ro_binds: &[PathBuf],
    is_untrusted: bool,
    skip_child_replay: bool,
    pinned_dir_raw_fd: Option<i32>,
    per_worker_rlimit_mb: Option<u64>,
    audit_forks: Option<usize>,
    strict_axioms: bool,
) -> Result<std::process::Output> {
    record_scheduler_test_event("audit_subprocess_start", mod_names);
    let (mut cmd, timeout) = crate::zygote::kernel_reader_command(
        store_root, cfg, lean_path_env, extra_ro_binds, is_untrusted,
    )?;
    // The budget-derived hard cap reaches `--audit-modules` workers too, so
    // `--max-memory-mb` means the same thing on the audit path as on the replay path.
    let applied_rlimit_mb = if is_untrusted { None } else { per_worker_rlimit_mb };
    if let Some(mb) = applied_rlimit_mb {
        crate::zygote::ReplayWorkerBudget::apply_worker_rlimit(&mut cmd, mb);
    }
    cmd.arg("--audit-modules");
    if skip_child_replay {
        cmd.arg("--skip-child-replay");
    }
    if let Some(n) = audit_forks {
        cmd.arg(format!("--audit-forks={n}"));
    }
    if audit_forks.is_some() || strict_axioms {
        cmd.env("TURBO_LEAN_STRICT_STANDARD_AXIOMS", "1");
    }
    for a in crate::zygote::pinned_ffi_allow_args(cfg, mod_names) {
        cmd.arg(a);
    }
    for m in mod_names {
        cmd.arg(m);
    }
    let out =
        run_command_with_timeout_pinned_fd(&mut cmd, timeout, is_untrusted, pinned_dir_raw_fd);
    record_scheduler_test_event("audit_subprocess_end", mod_names);
    #[cfg(test)]
    if audit_forks.is_some() {
        let fault = AUDIT_FANOUT_TEST_FAULT.get().and_then(|l| l.lock().ok()).and_then(|g| *g);
        if fault == Some("hang") {
            anyhow::bail!("injected audit fanout parent hang (timeout)");
        }
        if let Some(f) = fault {
            return inject_audit_fanout_fault(f, out, mod_names, audit_forks);
        }
    }
    out
}

/// Test-only fanout-parent fault injection (`w1_audit_fallback`): the fault replaces the
/// real exec output; `hang` is handled by the caller above, other faults pass `out` through.
#[cfg(test)]
fn inject_audit_fanout_fault(
    fault: &'static str,
    out: Result<std::process::Output>,
    mod_names: &[String],
    audit_forks: Option<usize>,
) -> Result<std::process::Output> {
    use std::os::unix::process::ExitStatusExt;
    let output = |status: i32, stdout: Vec<u8>| std::process::Output {
        status: std::process::ExitStatus::from_raw(status << 8),
        stdout,
        stderr: Vec::new(),
    };
    match fault {
        "exit" => Ok(output(9, Vec::new())), // a fanout parent that dies before any verdict
        "truncated" => out.map(|mut o| { o.stdout.truncate(o.stdout.len().saturating_sub(28)); o }),
        // A well-formed negative on an otherwise clean batch: the all-pass stock re-audit
        // must contradict it into a hard dispatch discrepancy, never an authority upgrade.
        "negative" => Ok(output(1, format!(
            "{{\"ok\":false,\"audited\":[{}],\"violations\":[\"injected negative\"],\"audit_forks\":{n},\"shards_completed\":{n}}}",
            mod_names.iter().map(|m| format!("\"{m}\"")).collect::<Vec<_>>().join(","),
            n = audit_forks.unwrap_or(0),
        ).into_bytes())),
        _ => out,
    }
}

/// Parse a sharded fast reply: one clean JSON record confirming `audit_forks == shards`,
/// then the stock reply validation. `Ok(Some(..))` is the all-shards clean pass with the
/// per-module CSimp posture; `Ok(None)` is the well-formed negative verdict (every shard
/// completed and validated, the batch is rejected); `Err` is an infrastructure failure
/// (no verdict) that must fall back to the stock ladder.
pub(super) fn parse_audit_fanout_reply(
    out: &std::process::Output,
    mod_names: &[String],
    shards: usize,
) -> Result<Option<BTreeMap<String, Vec<String>>>> {
    let stdout_str = String::from_utf8_lossy(&out.stdout);
    let json_line = stdout_str.lines().rev().map(str::trim)
        .find(|l| l.starts_with('{') && l.ends_with('}')).unwrap_or("");
    let v: serde_json::Value = serde_json::from_str(json_line)
        .map_err(|_| anyhow::anyhow!("audit fanout: no clean JSON reply record (exit={})", out.status))?;
    let num = |k: &str| v.get(k).and_then(|x| x.as_u64());
    anyhow::ensure!(
        num("audit_forks") == Some(shards as u64),
        "audit fanout: worker never confirmed `--audit-forks={shards}`: {json_line}"
    );
    let has_violations = v.get("violations").and_then(|x| x.as_array()).is_some_and(|a| !a.is_empty());
    if v.get("ok").and_then(|x| x.as_bool()) == Some(false) {
        // Well-formed negative: every shard completed and validated, the batch is rejected.
        anyhow::ensure!(
            num("shards_completed") == Some(shards as u64) && has_violations,
            "audit fanout: malformed negative verdict: {json_line}"
        );
        return Ok(None);
    }
    anyhow::ensure!(
        num("shards_completed") == Some(shards as u64),
        "audit fanout: only {:?} of {shards} shards completed: {json_line}",
        num("shards_completed")
    );
    parse_worker_audit_reply_with_csimp(out, mod_names).map(Some)
}

#[allow(clippy::too_many_arguments)]
fn run_audit_chunk_subprocess_inner(
    store_root: &Path,
    cfg: &ProjectConfig,
    mod_names: &[String],
    lean_path_env: &str,
    extra_ro_binds: &[PathBuf],
    is_untrusted: bool,
    skip_child_replay: bool,
    pinned_dir_raw_fd: Option<i32>,
    per_worker_rlimit_mb: Option<u64>,
    top_level: bool,
    strict_axioms: bool,
) -> Result<BTreeMap<String, Vec<String>>> {
    if mod_names.is_empty() || mod_names.iter().any(|m| m.trim().is_empty()) {
        anyhow::bail!("In-kernel `.olean` audit received an empty module name: fail-closed");
    }
    let out = spawn_audit_worker(store_root, cfg, mod_names, lean_path_env, extra_ro_binds,
        is_untrusted, skip_child_replay, pinned_dir_raw_fd, per_worker_rlimit_mb, None,
        strict_axioms);
    let chunk_status = out.as_ref().ok().map(|o| o.status);
    // An allocation failure under the worker cap names the knob inside the error
    // message itself, so `error_names_memory_cap` can classify it and a `{}` display
    // keeps the exit status, module list and stderr beside the attribution.
    let attempt = out.and_then(|o| {
        parse_worker_audit_reply_with_csimp(&o, mod_names).map_err(|e| {
            crate::zygote::append_memory_kill_note(
                e,
                &o.status,
                &String::from_utf8_lossy(&o.stderr),
                if is_untrusted { None } else { per_worker_rlimit_mb },
            )
        })
    });
    match attempt {
        Ok(csimp) => Ok(csimp),
        // The top-level chunk itself provably died under the cap: its whole closure
        // union was over the share, so bisecting here would redo full-closure loads
        // under the same cap level by level. Hand the error back marked; the scheduler
        // retries at half size and records per-module outcomes.
        Err(e)
            if top_level
                && mod_names.len() > 1
                && crate::zygote::ReplayWorkerBudget::error_names_definite_memory_cap(&e) =>
        {
            Err(match chunk_status {
                Some(st) => e.context(WholeChunkMemoryCapHit(st)),
                None => e,
            })
        }
        // An ordinary failure bisects to isolate the failing module. A nested level
        // bisects even on a cap hit, so sibling halves that already audited cleanly
        // are kept and a cap failure isolates to the modules whose own run exceeds
        // the share.
        Err(_) if mod_names.len() > 1 => {
            let mid = mod_names.len() / 2;
            let halves = run_audit_chunk_subprocess_inner(
                store_root,
                cfg,
                &mod_names[..mid],
                lean_path_env,
                extra_ro_binds,
                is_untrusted,
                skip_child_replay,
                pinned_dir_raw_fd,
                per_worker_rlimit_mb,
                false,
                strict_axioms,
            )
            .and_then(|mut left| {
                let right = run_audit_chunk_subprocess_inner(
                    store_root,
                    cfg,
                    &mod_names[mid..],
                    lean_path_env,
                    extra_ro_binds,
                    is_untrusted,
                    skip_child_replay,
                    pinned_dir_raw_fd,
                    per_worker_rlimit_mb,
                    false,
                    strict_axioms,
                )?;
                for (k, vs) in right {
                    let slot = left.entry(k).or_default();
                    slot.extend(vs);
                    slot.sort();
                    slot.dedup();
                }
                Ok(left)
            });
            match halves {
                Ok(combined_csimp) => {
                    // Both halves audited cleanly: the batch child's failure was
                    // recovered.
                    if let Some(st) = chunk_status {
                        crate::shm_cache::forgive_child_exit_status(&st);
                    }
                    Ok(combined_csimp)
                }
                // The bisection did not recover every module, so this level's child
                // crash stays recorded. Every failing level pushes its own status
                // onto the carrier, so the scheduler's per-module retry can withdraw
                // all of them — the chunk child's, each failing nested level's and
                // the failing single's — once every module passes alone.
                Err(e) => Err(carry_failed_chunk_child_status(e, chunk_status)),
            }
        }
        // A nested single's own failing exit joins the carrier too; its recorded
        // crash is as recoverable by the scheduler's retry as the levels' above. A
        // top-level single's error is itself the per-module outcome (no later retry
        // ever forgives it), so it keeps its own message outermost.
        Err(e) if !top_level => Err(carry_failed_chunk_child_status(e, chunk_status)),
        Err(e) => Err(e),
    }
}

pub(super) struct AuditBatchWorkerResult {
    pub(super) outcomes: AuditBatchWorkerOutcome,
    pub(super) csimp_observations:
        HashMap<String, (crate::kernel::CompiledModuleCsimpObservation, Vec<String>)>,
}

pub(super) type ModuleSnapshotAuthority = (std::sync::Arc<crate::zygote::ClosureSnapshot>, bool, bool);
pub(super) enum ModuleAuditAuthority {
    Snapshot(ModuleSnapshotAuthority),
    FastStore(VerifiedFastStoreAuthority),
    FastLocalUnaudited(String),
}
pub(super) type PerModuleAuditOutcome = (Result<()>, Option<ModuleAuditAuthority>);
pub(super) type AuditBatchWorkerOutcome = HashMap<String, PerModuleAuditOutcome>;

/// One retry at half size for an audit chunk whose own run died under the per-worker
/// memory cap: a worker loads the UNION of its modules' import closures, so halves with
/// smaller unions can pass where the whole chunk could not. A multi-module half that
/// still fails goes through `retry_singles` (never a wholesale failure record: modules
/// that pass alone must pass, and a run whose sibling half audited cleanly must not
/// report those modules as failed); a one-module half's error is recorded directly.
/// A half whose per-module retry fully recovers has every child exit status its error
/// carried withdrawn — the half child's own, and any its internal bisection left
/// unforgiven — so a later real failure's receipt never shows a recovered crash.
/// Returns true when every module of the chunk recovered.
pub(super) fn recover_capped_chunk(
    per_mod: &mut AuditBatchWorkerOutcome,
    chunk: &[String],
    run_half: &mut dyn FnMut(&[String]) -> Result<()>,
    record_pass: &mut dyn FnMut(&mut AuditBatchWorkerOutcome, &String),
    retry_singles: &mut dyn FnMut(&mut AuditBatchWorkerOutcome, &[String]) -> bool,
) -> bool {
    let mut recovered = true;
    let mid = chunk.len() / 2;
    for half in [&chunk[..mid], &chunk[mid..]] {
        if half.is_empty() {
            continue;
        }
        match run_half(half) {
            Ok(()) => {
                for m in half {
                    record_pass(per_mod, m);
                }
            }
            Err(half_err) if half.len() == 1 => {
                // One module: its error is already per-module.
                recovered = false;
                per_mod.insert(half[0].clone(), (Err(half_err), None));
            }
            Err(half_err) => {
                // The half still failed (its union capped again, or an isolated
                // failure surfaced from its internal bisection): the per-module retry
                // decides each module on its own run, under the smallest possible
                // closure union.
                let half_statuses = chunk_child_statuses(&half_err);
                if retry_singles(per_mod, half) {
                    // Every module of the half passed alone, so every crash the
                    // half's error carried — the half child's own, and any its
                    // internal bisection left unforgiven — was recovered: withdraw
                    // their recorded exit statuses the way the chunk-level recovery
                    // does, or a later real failure's receipt would show a recovered
                    // crash.
                    for st in &half_statuses {
                        crate::shm_cache::forgive_child_exit_status(st);
                    }
                } else {
                    recovered = false;
                }
            }
        }
    }
    recovered
}

/// The recorded child exit statuses a failed chunk or half error carries, whichever
/// marker routed it: the definite-cap marker's single status, or every status the
/// plain crash carrier accumulated on its way up the bisection.
fn chunk_child_statuses(err: &anyhow::Error) -> Vec<std::process::ExitStatus> {
    if let Some(hit) = err.downcast_ref::<WholeChunkMemoryCapHit>() {
        return vec![hit.0];
    }
    err.downcast_ref::<ChunkChildCrash>()
        .map(|crash| crash.0.clone())
        .unwrap_or_default()
}

/// Route a failed audit chunk to its recovery and record per-module outcomes: a
/// one-module chunk records its error directly; a chunk whose own child provably died
/// under the per-worker memory cap (the [`WholeChunkMemoryCapHit`] marker) retries at
/// half size, then per module, through [`recover_capped_chunk`]; any other chunk
/// failure retries the whole chunk one module at a time. A recovery that re-proves all
/// of a chunk's modules withdraws every recorded child exit status the chunk's error
/// carried: the chunk child's own, and every failing nested level's and single's that
/// its bisection left unforgiven.
pub(super) fn recover_failed_chunk(
    per_mod: &mut AuditBatchWorkerOutcome,
    chunk: &[String],
    chunk_err: anyhow::Error,
    run_half: &mut dyn FnMut(&[String]) -> Result<()>,
    record_pass: &mut dyn FnMut(&mut AuditBatchWorkerOutcome, &String),
    retry_singles: &mut dyn FnMut(&mut AuditBatchWorkerOutcome, &[String]) -> bool,
) {
    if chunk.len() == 1 {
        per_mod.insert(chunk[0].clone(), (Err(chunk_err), None));
    } else if let Some(cap_hit) = chunk_err.downcast_ref::<WholeChunkMemoryCapHit>().copied() {
        // The chunk's own run provably died under the per-worker memory cap (the
        // marker is attached only then, never for a cap note that bubbled up from a
        // nested bisection level): retry at half size first, then per module, through
        // `recover_capped_chunk`.
        let recovered = recover_capped_chunk(per_mod, chunk, run_half, record_pass, retry_singles);
        if recovered {
            // The halves and singles recovered everything the chunk child crashed on:
            // clear its recorded exit, as the other recovery paths do, so a later real
            // failure's receipt never shows this recovered crash.
            crate::shm_cache::forgive_child_exit_status(&cap_hit.0);
        }
    } else {
        // No definite-cap marker: the chunk's internal bisection already ran and
        // failed somewhere, so retry the whole chunk one module at a time. When every
        // module passes alone, every crash the chunk's error carried (the
        // `ChunkChildCrash` statuses: the chunk child's own, each failing nested
        // level's and the failing single's) was recovered: withdraw each recorded
        // exit status like the marked path above. A level whose own bisection
        // recovered already forgave itself and carries nothing here.
        let chunk_statuses = chunk_child_statuses(&chunk_err);
        if retry_singles(per_mod, chunk) {
            for st in &chunk_statuses {
                crate::shm_cache::forgive_child_exit_status(st);
            }
        }
    }
}

/// Attach the union-replay diagnostic (one short knob-naming line) to a per-dependency
/// single's error, but only when the single's own failure is resource-shaped — a typed
/// [`CommandTimedOut`], or an error whose chain names the per-worker memory cap — since
/// those are the failures the union-level cause plausibly explains. An unrelated
/// failure (a real kernel rejection of that dependency) keeps its own message
/// outermost, so a `{}` consumer sees the rejection with its exit code and stderr,
/// never timeout or memory advice (the rule `append_memory_kill_note` was written to
/// keep). `.context` keeps the typed chain (`CommandTimedOut`).
pub(super) fn attach_union_replay_diag(
    e: anyhow::Error,
    union_replay_diag: Option<&str>,
) -> anyhow::Error {
    let single_is_resource_shaped = e.downcast_ref::<CommandTimedOut>().is_some()
        || crate::zygote::ReplayWorkerBudget::error_names_memory_cap(&e);
    match union_replay_diag {
        Some(diag) if single_is_resource_shaped => e.context(format!(
            "the union replay of this batch first failed: {diag}"
        )),
        _ => e,
    }
}

#[allow(dead_code)]
pub(super) fn run_audit_or_replay_batch_worker_bound(
    store_root: &Path,
    cfg: &ProjectConfig,
    dag: &ModuleDag,
    mod_names: &[String],
    snap: &std::sync::Arc<crate::zygote::ClosureSnapshot>,
    live_lean_path_env: &str,
    is_untrusted: bool,
) -> Result<AuditBatchWorkerOutcome> {
    run_audit_or_replay_batch_worker_bound_with_csimp(
        store_root,
        cfg,
        dag,
        mod_names,
        snap,
        live_lean_path_env,
        is_untrusted,
    )
    .map(|r| r.outcomes)
}

pub(super) fn run_audit_or_replay_batch_worker_bound_with_csimp(
    store_root: &Path,
    cfg: &ProjectConfig,
    dag: &ModuleDag,
    mod_names: &[String],
    snap: &std::sync::Arc<crate::zygote::ClosureSnapshot>,
    live_lean_path_env: &str,
    is_untrusted: bool,
) -> Result<AuditBatchWorkerResult> {
    let (snap_lp, snap_dir) =
        crate::zygote::ensure_bound_audit_closure(snap, "sched_audit_before_replay")?;
    let pinned_fd = crate::zygote::snapshot_pinned_dir_raw_fd(snap);
    let parent_snap_lp =
        crate::zygote::snapshot_parent_search_path(snap).unwrap_or_else(|| snap_lp.clone());
    let snap_binds: Vec<PathBuf> = if is_untrusted {
        vec![snap_dir]
    } else {
        Vec::new()
    };

    let (mut audit, replay): (Vec<String>, Vec<String>) = mod_names
        .iter()
        .cloned()
        .partition(|m| {
            is_untrusted
                || dag.nodes.get(m).is_none_or(|n| n.is_root_pkg)
                || crate::splitter::module_has_allowed_ffi(m)
        });
    audit.sort();
    audit.dedup();
    let audited_set: HashSet<String> = audit.iter().cloned().collect();
    let mut replay_sorted = replay;
    replay_sorted.sort();
    replay_sorted.dedup();
    // Exact per-module scoped `@[csimp]` entries returned directly by `ZygoteWorker.lean`
    // from `Lean.Compiler.CSimp.ext.ext.getModuleEntries env mIdx` (zero bisection, zero
    // sibling/ancestor masking, preserves `global:` vs `scoped:<ns>:`).
    let merged_module_csimp = std::sync::Mutex::new(BTreeMap::<String, Vec<String>>::new());
    let record_mod_csimp = |map: BTreeMap<String, Vec<String>>| {
        if map.is_empty() {
            return;
        }
        if let Ok(mut g) = merged_module_csimp.lock() {
            for (k, vs) in map {
                let slot = g.entry(k).or_default();
                slot.extend(vs);
                slot.sort();
                slot.dedup();
            }
        }
    };

    let mut per_mod: AuditBatchWorkerOutcome = HashMap::with_capacity(mod_names.len());
    let mut snap_replayed: HashSet<String> = HashSet::new();
    if !is_untrusted {
        if let Ok(worker_store) = TurboStore::open(Some(store_root)) {
            let live_batch = ReplayLookupBatchCache::new(&worker_store, cfg, live_lean_path_env);
            let mut snap_batch = ReplayLookupBatchCache::new(&worker_store, cfg, &parent_snap_lp);
            for m in audit.iter().chain(replay_sorted.iter()) {
                let Some(snap_olean) = snap_batch.resolve_module_olean(m) else {
                    continue;
                };
                let Some((ref orig_olean, _)) = snap.entries.get(m).and_then(|e| e.as_ref()) else {
                    continue;
                };
                let binds_policy = live_batch.is_root_module_olean(orig_olean);
                if snap_batch.is_replayed_in_store_with_binds_policy(
                    &worker_store,
                    cfg,
                    m,
                    &snap_olean,
                    binds_policy,
                ) {
                    snap_replayed.insert(m.clone());
                }
            }
        }
    }

    let need_replay_audit: Vec<String> = audit
        .iter()
        .filter(|m| is_untrusted || !snap_replayed.contains(*m))
        .cloned()
        .collect();
    let need_replay_dep: Vec<String> = replay_sorted
        .iter()
        .filter(|m| !snap_replayed.contains(*m))
        .cloned()
        .collect();
    let mut pre_replayed = need_replay_audit.is_empty() && !is_untrusted;
    // A union replay that timed out or died under the per-worker memory cap names the
    // knob to raise; the diagnostic rides along so a module that still fails after the
    // smaller-unit retries below names the union-level cause beside its own error.
    let mut union_replay_diag: Option<String> = None;
    if is_untrusted && audit.len() > 1 {
        crate::zygote::kernel_replay_modules_exec_pinned(
            store_root,
            cfg,
            &audit,
            &snap_lp,
            &snap_binds,
            true,
            None,
            None,
        )?;
        let _ = crate::zygote::ensure_bound_audit_closure(snap, "sched_audit_after_replay")?;
        pre_replayed = true;
    } else if !is_untrusted && need_replay_audit.len() + need_replay_dep.len() > 1 {
        let mut union_replay = Vec::with_capacity(need_replay_audit.len() + need_replay_dep.len());
        union_replay.extend(need_replay_audit.iter().cloned());
        union_replay.extend(need_replay_dep.iter().cloned());
        union_replay.sort();
        union_replay.dedup();
        match crate::zygote::kernel_replay_modules_exec_pinned(
            store_root,
            cfg,
            &union_replay,
            &parent_snap_lp,
            &[],
            false,
            pinned_fd,
            None,
        ) {
            Ok(()) => {
                let _ =
                    crate::zygote::ensure_bound_audit_closure(snap, "sched_audit_after_replay")?;
                pre_replayed = true;
                for m in &replay_sorted {
                    let record_rep = !snap_replayed.contains(m);
                    per_mod.insert(
                        m.clone(),
                        (
                            Ok(()),
                            Some(ModuleAuditAuthority::Snapshot((
                                std::sync::Arc::clone(snap),
                                record_rep,
                                false,
                            ))),
                        ),
                    );
                }
                replay_sorted.clear();
            }
            // The union replay never covers a single module here (the audit and
            // dependency sets are disjoint and sum to more than one), so a timeout or a
            // cap hit at the union's share is not final: the audit chunks and the
            // per-dependency fallback below retry smaller units, and either can absorb
            // the failure. Fall through — like any other union failure — and keep ONE
            // short knob-naming line (never the whole child payload) for the
            // per-dependency replay errors below; the audit chunks re-run their replay
            // capped and carry their own diagnostics.
            Err(e) => {
                if e.downcast_ref::<CommandTimedOut>().is_some()
                    || crate::zygote::ReplayWorkerBudget::error_names_memory_cap(&e)
                {
                    let full = format!("{e:#}");
                    let line = full
                        .lines()
                        .find(|l| l.contains("exceeded its") || l.contains("per-worker"))
                        .or_else(|| full.lines().next())
                        .unwrap_or("")
                        .trim()
                        .to_string();
                    union_replay_diag = Some(line);
                }
            }
        }
    } else if !is_untrusted && need_replay_dep.is_empty() && !replay_sorted.is_empty() {
        for m in &replay_sorted {
            per_mod.insert(
                m.clone(),
                (
                    Ok(()),
                    Some(ModuleAuditAuthority::Snapshot((
                        std::sync::Arc::clone(snap),
                        false,
                        false,
                    ))),
                ),
            );
        }
        replay_sorted.clear();
    }

    let explicit_audit_batch = std::env::var("TURBO_LEAN_AUDIT_BATCH_SIZE")
        .ok()
        .and_then(|s| s.trim().parse::<usize>().ok())
        .filter(|&v| v > 0);
    // One budget-derived hard cap for every audit/replay subprocess this batch worker
    // spawns: the per-worker share at the same worker count the replay fan-outs read
    // (`replay_jobs_env`, so a pre-clamped `TURBO_LEAN_REPLAY_JOBS` drives both). The
    // dependency singles below run under the same cap rather than the whole budget,
    // because sibling batch workers can run concurrently against the one budget.
    // Untrusted readers keep the sandbox's own fixed cap (the callee ignores it).
    let audit_rlimit_mb = if is_untrusted {
        None
    } else {
        crate::zygote::replay_worker_budget_with_jobs(crate::zygote::replay_jobs_env(), false)
            .per_worker_memory_mb
            .map(crate::zygote::rlimit_mb_for_worker_share)
    };
    let record_snapshot_pass = |per_mod: &mut AuditBatchWorkerOutcome, m: &String| {
        let record_rep = !is_untrusted && !snap_replayed.contains(m);
        let record_aud = !is_untrusted;
        per_mod.insert(
            m.clone(),
            (
                Ok(()),
                Some(ModuleAuditAuthority::Snapshot((
                    std::sync::Arc::clone(snap),
                    record_rep,
                    record_aud,
                ))),
            ),
        );
    };
    // W1 (PR-C2) §2.6: once the sharded parent is admitted, every fallback retry it enters
    // (stock chunks, halves, singles) runs with `TURBO_LEAN_STRICT_STANDARD_AXIOMS=1`.
    let strict_fallback = std::sync::atomic::AtomicBool::new(false);
    // Retry `mods` one module at a time, recording each outcome; true when every
    // module passed.
    let per_module_retry = |per_mod: &mut AuditBatchWorkerOutcome, mods: &[String]| -> bool {
        let mut all_ok = true;
        for m in mods {
            let single_skip_replay = (is_untrusted && pre_replayed)
                || (!is_untrusted && (pre_replayed || snap_replayed.contains(m)));
            let single_res =
                crate::zygote::ensure_bound_audit_closure(snap, "sched_audit_before_chunk")
                    .and_then(|_| {
                        let mod_csimp = run_audit_chunk_subprocess_with_csimp(
                            store_root,
                            cfg,
                            std::slice::from_ref(m),
                            &snap_lp,
                            &snap_binds,
                            is_untrusted,
                            single_skip_replay,
                            pinned_fd,
                            audit_rlimit_mb,
                            strict_fallback.load(std::sync::atomic::Ordering::Relaxed),
                        )?;
                        record_mod_csimp(mod_csimp);
                        let _ = crate::zygote::ensure_bound_audit_closure(
                            snap,
                            "sched_audit_after_chunk",
                        )?;
                        Ok(())
                    });
            match single_res {
                Ok(()) => record_snapshot_pass(per_mod, m),
                Err(e) => {
                    all_ok = false;
                    per_mod.insert(m.clone(), (Err(e), None));
                }
            }
        }
        all_ok
    };

    let audit_chunk_worker = |chunk: &[String]| -> Result<AuditBatchWorkerOutcome> {
        let mut chunk_outcomes: AuditBatchWorkerOutcome = HashMap::with_capacity(chunk.len());
        let _ = crate::zygote::ensure_bound_audit_closure(snap, "sched_audit_before_chunk")?;
        let chunk_skip_replay = (is_untrusted && pre_replayed)
            || (!is_untrusted
                && (pre_replayed || chunk.iter().all(|m| snap_replayed.contains(m))));
        match run_audit_chunk_subprocess_with_csimp(
            store_root,
            cfg,
            chunk,
            &snap_lp,
            &snap_binds,
            is_untrusted,
            chunk_skip_replay,
            pinned_fd,
            audit_rlimit_mb,
            strict_fallback.load(std::sync::atomic::Ordering::Relaxed),
        ) {
            Ok(mod_csimp) => {
                record_mod_csimp(mod_csimp);
                let _ = crate::zygote::ensure_bound_audit_closure(snap, "sched_audit_after_chunk")?;
                for m in chunk {
                    record_snapshot_pass(&mut chunk_outcomes, m);
                }
            }
            Err(chunk_err) => {
                let mut run_half = |half: &[String]| -> Result<()> {
                    let half_skip_replay = (is_untrusted && pre_replayed)
                        || (!is_untrusted
                            && (pre_replayed || half.iter().all(|m| snap_replayed.contains(m))));
                    let _ = crate::zygote::ensure_bound_audit_closure(
                        snap,
                        "sched_audit_before_chunk",
                    )?;
                    let mod_csimp = run_audit_chunk_subprocess_with_csimp(
                        store_root,
                        cfg,
                        half,
                        &snap_lp,
                        &snap_binds,
                        is_untrusted,
                        half_skip_replay,
                        pinned_fd,
                        audit_rlimit_mb,
                        strict_fallback.load(std::sync::atomic::Ordering::Relaxed),
                    )?;
                    record_mod_csimp(mod_csimp);
                    let _ = crate::zygote::ensure_bound_audit_closure(
                        snap,
                        "sched_audit_after_chunk",
                    )?;
                    Ok(())
                };
                recover_failed_chunk(
                    &mut chunk_outcomes,
                    chunk,
                    chunk_err,
                    &mut run_half,
                    &mut |per_mod, m| record_snapshot_pass(per_mod, m),
                    &mut |per_mod, mods| per_module_retry(per_mod, mods),
                );
            }
        }
        Ok(chunk_outcomes)
    };

    let mut fanout_rejected: Option<String> = None;
    'audit_chunks: {
    if !is_untrusted && explicit_audit_batch.is_none() && audit.len() > 8 {
        // Trusted-mode memory-bounded parallel audit.chunks (strictly after replay phase),
        // also bounded by `TURBO_LEAN_JOBS` so overlapped audit workers never oversubscribe
        // CPU cores alongside active compile workers.
        let worker_budget =
            crate::zygote::replay_worker_budget_with_jobs(crate::zygote::replay_jobs_env(), false)
                .parallelism;
        let jobs_cap = std::env::var("TURBO_LEAN_JOBS")
            .ok()
            .and_then(|s| s.trim().parse::<usize>().ok())
            .filter(|&n| n > 0)
            .unwrap_or(8);
        // EXP-A03: amortize policy import only within already dispatched work.
        // This branch excludes untrusted mode and explicit audit batch settings.
        let min_chunk = match std::env::var("TURBO_LEAN_POLICY_CHUNK").as_deref() {
            Ok("16") => 16,
            Ok("32") => 32,
            _ => 8,
        };
        let parallelism = worker_budget
            .min(jobs_cap)
            .min(audit.len().div_ceil(min_chunk))
            .clamp(1, 4);
        let chunk_sz = audit.len().div_ceil(parallelism).clamp(min_chunk, 64);
        let chunks: Vec<&[String]> = audit.chunks(chunk_sz).collect();
        if chunks.len() > 1 && parallelism > 1 {
            // W1 (PR-C2): one shared parent exec instead of sibling execs. A complete clean
            // pass bypasses the chunk loop; a well-formed negative runs the stock ladder once
            // for attribution; any infrastructure failure discards the attempt and falls back
            // (the pin revalidation stays fatal on changed bytes).
            if let Some(fan) = audit_fanout(pre_replayed, chunks.len(), parallelism, pinned_fd.is_some()) {
                // §2.6: from admission on, every fallback retry this batch worker enters runs
                // the same strict standard-axiom policy as the sharded parent.
                strict_fallback.store(true, std::sync::atomic::Ordering::Relaxed);
                // §2.2: the pin revalidation stays fatal on changed bytes, so both checks are
                // hoisted out of the attempt — a mismatch fails closed immediately and never
                // reaches the `Err(_) => {}` stock-ladder fallback below.
                let _ = crate::zygote::ensure_bound_audit_closure(snap, "sched_audit_before_chunk")?;
                let fanout_attempt = || -> Result<Option<BTreeMap<String, Vec<String>>>> {
                    let out = spawn_audit_worker(store_root, cfg, &audit, &snap_lp, &snap_binds,
                        is_untrusted, true, pinned_fd, audit_rlimit_mb, Some(fan.shards), false);
                    out.and_then(|o| parse_audit_fanout_reply(&o, &audit, fan.shards))
                };
                let fanout_verdict = fanout_attempt();
                let _ = crate::zygote::ensure_bound_audit_closure(snap, "sched_audit_after_chunk")?;
                match fanout_verdict {
                    Ok(Some(mod_csimp)) => {
                        record_mod_csimp(mod_csimp);
                        for m in &audit {
                            record_snapshot_pass(&mut per_mod, m);
                        }
                        break 'audit_chunks;
                    }
                    Ok(None) => fanout_rejected = Some(format!(
                        "sharded audit parent rejected the batch (--audit-forks={})", fan.shards)),
                    Err(_) => {}
                }
            }
            let chunk_results: Vec<Result<AuditBatchWorkerOutcome>> = std::thread::scope(|s| {
                let mut handles = Vec::with_capacity(chunks.len());
                for chunk in chunks {
                    let worker = &audit_chunk_worker;
                    handles.push(s.spawn(move || worker(chunk)));
                }
                handles
                    .into_iter()
                    .map(|h| {
                        h.join().unwrap_or_else(|_| {
                            Err(anyhow::anyhow!(
                                "Parallel audit chunk worker panicked: fail-closed"
                            ))
                        })
                    })
                    .collect()
            });
            for chunk_res in chunk_results {
                for (m, outcome) in chunk_res? {
                    per_mod.insert(m, outcome);
                }
            }
        } else {
            for chunk in chunks {
                for (m, outcome) in audit_chunk_worker(chunk)? {
                    per_mod.insert(m, outcome);
                }
            }
        }
    } else {
        let audit_chunk_sz = match explicit_audit_batch {
            Some(sz) => sz,
            None if !is_untrusted => 128,
            None => scheduler_audit_batch_size(),
        };
        for chunk in audit.chunks(audit_chunk_sz) {
            for (m, outcome) in audit_chunk_worker(chunk)? {
                per_mod.insert(m, outcome);
            }
        }
    }
    } // 'audit_chunks

    // A well-formed sharded negative is never an upgrade: the stock re-audit attributes the
    // failures, and a clean all-pass contradicts it — a hard discrepancy, never authority.
    if let Some(rejection) = &fanout_rejected {
        anyhow::ensure!(
            !audit.iter().all(|m| per_mod.get(m).is_some_and(|(r, _)| r.is_ok())),
            "audit fanout dispatch discrepancy: {rejection}, but the stock re-audit passed every module; refusing to mint authority"
        );
    }

    for m in &replay_sorted {
        if m.trim().is_empty() {
            per_mod.insert(
                m.clone(),
                (
                    Err(anyhow::anyhow!(
                        "Kernel replay received an empty module name: fail-closed"
                    )),
                    None,
                ),
            );
            continue;
        }
        if !is_untrusted && snap_replayed.contains(m) {
            per_mod.insert(
                m.clone(),
                (
                    Ok(()),
                    Some(ModuleAuditAuthority::Snapshot((
                        std::sync::Arc::clone(snap),
                        false,
                        false,
                    ))),
                ),
            );
            continue;
        }
        record_scheduler_test_event("replay_subprocess_start", std::slice::from_ref(m));
        let res = (|| -> Result<()> {
            let _ = crate::zygote::ensure_bound_audit_closure(snap, "sched_replay_before_single")?;
            let (mut cmd, timeout) =
                crate::zygote::kernel_reader_command(store_root, cfg, &snap_lp, &[], false)?;
            // This per-dependency fallback redoes the union replay's work, so it runs
            // under the same budget-derived cap as the audit chunks (one cap per batch
            // worker, since sibling batch workers can run concurrently) and its failure
            // carries the memory-cap note — this was the one path that still ran
            // uncapped.
            if let Some(mb) = audit_rlimit_mb {
                crate::zygote::ReplayWorkerBudget::apply_worker_rlimit(&mut cmd, mb);
            }
            cmd.args(["--kernel-replay-module", m.as_str()]);
            let out = run_command_with_timeout_pinned_fd(&mut cmd, timeout, false, pinned_fd)
                .map_err(|e| {
                    crate::zygote::reader_timeout_context(
                        e,
                        &format!("independent kernel replay of `{m}`"),
                        timeout,
                        "raise `TURBO_LEAN_AUDIT_TIMEOUT_SECS`",
                        "Failed to execute independent kernel replay (`--kernel-replay-module`)",
                    )
                })?;
            anyhow::ensure!(
                out.status.success(),
                "[TurboLean.KernelReplay] independent kernel re-check of dependency `{}` failed (exit={}):\n{}{}",
                m,
                out.status,
                String::from_utf8_lossy(&out.stderr).trim(),
                crate::zygote::ReplayWorkerBudget::memory_kill_note(
                    &out.status,
                    &String::from_utf8_lossy(&out.stderr),
                    audit_rlimit_mb
                )
            );
            crate::zygote::check_replay_diagnostics(&out, std::slice::from_ref(m))?;
            let _ = crate::zygote::ensure_bound_audit_closure(snap, "sched_replay_after_single")?;
            Ok(())
        })();
        record_scheduler_test_event("replay_subprocess_end", std::slice::from_ref(m));
        match res {
            Ok(()) => {
                per_mod.insert(
                    m.clone(),
                    (
                        Ok(()),
                        Some(ModuleAuditAuthority::Snapshot((
                            std::sync::Arc::clone(snap),
                            true,
                            false,
                        ))),
                    ),
                );
            }
            Err(e) => {
                let e = attach_union_replay_diag(e, union_replay_diag.as_deref());
                per_mod.insert(m.clone(), (Err(e), None));
            }
        }
    }

    // G1: Direct per-module scoped `@[csimp]` / `@[scoped csimp]` attribution from
    // `ZygoteWorker.lean` (`Lean.Compiler.CSimp.ext.ext.getModuleEntries env mIdx`).
    // - Zero extra bisection subprocesses;
    // - 100% immune to sibling/ancestor retroactive `attribute [csimp]` masking;
    // - Preserves exact `global:` vs `scoped:<ns>:` scope tokens;
    // - Covers non-audited dependency modules via one batched `--dump-module-csimp` call.
    let mut mod_csimp_map = merged_module_csimp.into_inner().unwrap_or_default();
    let passing_replay_only: Vec<String> = mod_names
        .iter()
        .filter(|m| !audited_set.contains(*m) && per_mod.get(*m).is_some_and(|(r, _)| r.is_ok()))
        .cloned()
        .collect();
    let mut replay_dump_imports: BTreeMap<String, Vec<String>> = BTreeMap::new();
    if !passing_replay_only.is_empty() {
        match crate::zygote::ensure_bound_audit_closure(snap, "sched_csimp_replay_dump").and_then(
            |_| {
                crate::zygote::dump_module_csimp_with_zygote(
                    store_root,
                    cfg,
                    &passing_replay_only,
                    &snap_lp,
                    &snap_binds,
                    is_untrusted,
                    pinned_fd,
                )
            },
        ) {
            Ok(reply) => {
                for (k, vs) in reply.module_csimp {
                    let slot = mod_csimp_map.entry(k).or_default();
                    slot.extend(vs);
                    slot.sort();
                    slot.dedup();
                }
                replay_dump_imports = reply.module_imports;
            }
            Err(e) => {
                let msg = format!("{e:#}");
                for m in &passing_replay_only {
                    per_mod.insert(
                        m.clone(),
                        (
                            Err(anyhow::anyhow!(
                                "G1 fail-closed: failed to read compiled `@[csimp]` posture for dependency `{m}`: {msg}"
                            )),
                            None,
                        ),
                    );
                }
            }
        }
    }

    let mut csimp_observations: HashMap<
        String,
        (crate::kernel::CompiledModuleCsimpObservation, Vec<String>),
    > = HashMap::with_capacity(mod_names.len() + mod_csimp_map.len());
    let parse_one_mod = |m: &str,
                         imps: Vec<String>,
                         mut raw: Vec<String>|
     -> Result<(crate::kernel::CompiledModuleCsimpObservation, Vec<String>)> {
        raw.sort();
        raw.dedup();
        let mut entries = crate::kernel::parse_public_signature_csimp_entries(&raw)
            .with_context(|| format!("G1 fail-closed: invalid `@[csimp]` posture token for `{m}`"))?;
        entries.sort();
        entries.dedup();
        Ok((
            crate::kernel::CompiledModuleCsimpObservation {
                imports: imps,
                entries,
            },
            raw,
        ))
    };
    for m in mod_names {
        let passed = per_mod.get(m).is_some_and(|(r, _)| r.is_ok());
        if !passed {
            continue;
        }
        let mut imps = dag
            .nodes
            .get(m)
            .map(|n| {
                let mut v: Vec<String> = n.direct_dag_deps.iter().cloned().collect();
                v.extend(n.external_olean_deps.iter().map(|(em, _)| em.clone()));
                v
            })
            .or_else(|| replay_dump_imports.get(m).cloned())
            .unwrap_or_default();
        imps.sort();
        imps.dedup();
        let raw = mod_csimp_map.get(m).cloned().unwrap_or_default();
        match parse_one_mod(m, imps, raw) {
            Ok(pair) => {
                csimp_observations.insert(m.clone(), pair);
            }
            Err(e) => {
                per_mod.insert(m.clone(), (Err(e), None));
            }
        }
    }
    // Also surface any external/imported non-sysroot module entries seen in the loaded audit env
    // so downstream `compute_dep_csimp_posture` and workspace posture capture them automatically.
    for (ext_m, raw) in mod_csimp_map {
        if csimp_observations.contains_key(&ext_m) {
            continue;
        }
        let imps = replay_dump_imports.remove(&ext_m).unwrap_or_default();
        if let Ok(pair) = parse_one_mod(&ext_m, imps, raw) {
            csimp_observations.insert(ext_m, pair);
        }
    }

    Ok(AuditBatchWorkerResult {
        outcomes: per_mod,
        csimp_observations,
    })
}

#[allow(dead_code)]
pub(super) fn run_audit_or_replay_batch_worker(
    store_root: &Path,
    cfg: &ProjectConfig,
    dag: &ModuleDag,
    mod_names: &[String],
    lean_path_env: &str,
    is_untrusted: bool,
) -> Result<AuditBatchWorkerOutcome> {
    let mut epoch = crate::zygote::EpochAuditClosure::default();
    run_audit_or_replay_batch_worker_with_epoch(
        store_root,
        cfg,
        dag,
        mod_names,
        lean_path_env,
        is_untrusted,
        &mut epoch,
    )
    .map(|r| r.outcomes)
}

#[allow(clippy::too_many_arguments)]
#[allow(clippy::too_many_arguments)]
pub(super) fn run_audit_or_replay_batch_worker_with_epoch(
    store_root: &Path,
    cfg: &ProjectConfig,
    dag: &ModuleDag,
    mod_names: &[String],
    lean_path_env: &str,
    is_untrusted: bool,
    epoch: &mut crate::zygote::EpochAuditClosure,
) -> Result<AuditBatchWorkerResult> {
    if mod_names.is_empty() {
        return Ok(AuditBatchWorkerResult {
            outcomes: HashMap::new(),
            csimp_observations: HashMap::new(),
        });
    }
    if is_untrusted {
        crate::zygote::validate_untrusted_audit_caller_paths(cfg, lean_path_env, &[])?;
    }
    match crate::zygote::materialize_bound_audit_closure_in_epoch(
        cfg,
        mod_names,
        lean_path_env,
        epoch,
    ) {
        Ok(snap) => {
            let snap = std::sync::Arc::new(snap);
            run_audit_or_replay_batch_worker_bound_with_csimp(
                store_root,
                cfg,
                dag,
                mod_names,
                &snap,
                lean_path_env,
                is_untrusted,
            )
        }
        // Too little disk for the batch: each module alone would copy again, draining it.
        Err(e) if e.is::<crate::zygote::ClosureLowDisk>() => Err(e),
        Err(batch_err) if mod_names.len() == 1 => {
            let mut per_mod = HashMap::with_capacity(1);
            per_mod.insert(mod_names[0].clone(), (Err(batch_err), None));
            Ok(AuditBatchWorkerResult {
                outcomes: per_mod,
                csimp_observations: HashMap::new(),
            })
        }
        Err(_) => {
            let mut per_mod = HashMap::with_capacity(mod_names.len());
            let mut csimp_observations = HashMap::with_capacity(mod_names.len());
            for m in mod_names {
                let single_slice = std::slice::from_ref(m);
                match crate::zygote::materialize_bound_audit_closure_in_epoch(
                    cfg,
                    single_slice,
                    lean_path_env,
                    epoch,
                ) {
                    Ok(snap) => {
                        let snap = std::sync::Arc::new(snap);
                        match run_audit_or_replay_batch_worker_bound_with_csimp(
                            store_root,
                            cfg,
                            dag,
                            single_slice,
                            &snap,
                            lean_path_env,
                            is_untrusted,
                        ) {
                            Ok(mut sub) => {
                                if let Some(v) = sub.outcomes.remove(m) {
                                    per_mod.insert(m.clone(), v);
                                }
                                if let Some(obs) = sub.csimp_observations.remove(m) {
                                    csimp_observations.insert(m.clone(), obs);
                                }
                            }
                            Err(e) => {
                                per_mod.insert(m.clone(), (Err(e), None));
                            }
                        }
                    }
                    Err(e) => {
                        per_mod.insert(m.clone(), (Err(e), None));
                    }
                }
            }
            Ok(AuditBatchWorkerResult {
                outcomes: per_mod,
                csimp_observations,
            })
        }
    }
}

#[cfg(test)]
pub(crate) static BWRAP_TEST_ENV_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());

#[cfg(test)]
#[test]
pub(super) fn host_effects_module_compile_timeout_is_preserved_not_mislabelled() -> Result<()> {
    // A real `run_command_with_timeout` timeout: the typed cause survives labelling, the
    // message names the module and `module_timeout_secs`, never "Failed to invoke `lean`".
    let mut cmd = Command::new("/bin/sh");
    cmd.args(["-c", "sleep 5"]);
    let err = run_command_with_timeout(&mut cmd, std::time::Duration::from_millis(50), false)
        .expect_err("sleep 5 must time out after 50ms");
    let labelled =
        label_module_compile_run_err(err, Path::new("/usr/bin/lean"), "Foo.Bar", 300);
    assert!(labelled.downcast_ref::<CommandTimedOut>().is_some());
    let ctx = labelled
        .downcast_ref::<ModuleCompileTimedOut>()
        .expect("timeout context must be typed");
    assert_eq!(ctx.module, "Foo.Bar");
    assert_eq!(ctx.module_timeout_secs, 300);
    let full = format!("{labelled:#}");
    assert!(!full.contains("Failed to invoke"), "timeout mislabelled: {full}");
    assert!(full.contains("module `Foo.Bar` timed out"), "{full}");
    assert!(full.contains("module_timeout_secs=300"), "{full}");
    assert!(full.contains("`lean` command timed out after 50ms"), "{full}");

    // A genuine spawn failure keeps the "Failed to invoke" label and is not a timeout.
    let mut missing = Command::new("/nonexistent/turbo-lean-test-lean-bin");
    let spawn_err = run_command_with_timeout(&mut missing, std::time::Duration::from_secs(5), false)
        .expect_err("missing binary must fail to spawn");
    let spawn_labelled =
        label_module_compile_run_err(spawn_err, Path::new("/nonexistent/lean"), "Foo.Bar", 300);
    assert!(spawn_labelled.downcast_ref::<CommandTimedOut>().is_none());
    assert!(spawn_labelled.downcast_ref::<ModuleCompileTimedOut>().is_none());
    assert!(format!("{spawn_labelled}")
        .starts_with("Failed to invoke `lean` compiler (/nonexistent/lean) for module `Foo.Bar`"));
    Ok(())
}
