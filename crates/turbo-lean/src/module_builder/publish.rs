use super::*;

fn is_zero_usize(v: &usize) -> bool {
    *v == 0
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct NativeBuildReport {
    pub modules_total: usize,
    pub modules_compiled: usize,
    pub modules_cached: usize,
    pub modules_up_to_date_reused: usize,
    #[serde(skip)] pub modules_dirty_cone_fastforwarded: usize,
    pub waves_count: usize,
    pub config_digest: String,
    pub compiled_modules: Vec<String>,
    pub cached_modules: Vec<String>,
    #[serde(default)]
    pub cone_source_paths: Vec<PathBuf>,
    pub bwrap_used: bool,
    /// `[hygiene] test_modules` whose publication-gate rejection was reported, not fatal (built,
    /// never cached).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub modules_outside_publication_gate: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub transitive_csimp_posture_digest: Option<String>,
    #[serde(default, skip_serializing_if = "is_zero_usize")]
    pub rbe_remote_hits: usize,
    #[serde(default, skip_serializing_if = "is_zero_usize")]
    pub rbe_local_fallbacks: usize,
    #[serde(skip)]
    pub staged_target_paths: Vec<PathBuf>,
    /// Root-package modules of the built cone with their `.olean` paths (diagnostics report).
    #[serde(skip)]
    pub root_modules: Vec<(String, PathBuf)>,
    /// V3-NOOP-FASTPATH: true if any module in the DAG was classified `CacheEligibility::Never`.
    #[serde(skip)]
    pub has_never_cache_modules: bool,
    /// V3-NOOP-FASTPATH: true if any module in the DAG uses `include_str`/`include_bin` (or has unavailable analysis).
    #[serde(skip)]
    pub has_include_str_modules: bool,
    /// V3-NOOP-FASTPATH: `(path, required)` materialized artifact paths for stat-based no-op validation.
    #[serde(skip)]
    pub noop_artifact_paths: Vec<(PathBuf, bool)>,
}

pub fn run_seed_oleans_command(
    store: &mut TurboStore,
    json_output: bool,
    project_dir: PathBuf,
    targets: Vec<String>,
    jobs: usize,
) -> Result<()> {
    let t0 = std::time::Instant::now();
    let prev_jobs = std::env::var_os("TURBO_LEAN_JOBS");
    if jobs > 0 {
        std::env::set_var("TURBO_LEAN_JOBS", jobs.to_string());
    }
    let build_res = build_project_modules_native(
        store,
        &project_dir,
        &targets,
        "trusted",
        1,
        false,
        json_output,
        None,
    );
    match prev_jobs {
        Some(v) => std::env::set_var("TURBO_LEAN_JOBS", v),
        None if jobs > 0 => std::env::remove_var("TURBO_LEAN_JOBS"),
        None => {}
    }
    let report = build_res?;
    let elapsed_ms = t0.elapsed().as_millis() as u64;
    if json_output {
        println!(
            "{}",
            serde_json::to_string_pretty(&serde_json::json!({
                "status": "seeded_oleans",
                "targets": targets,
                "modules_total": report.modules_total,
                "modules_up_to_date_reused": report.modules_up_to_date_reused,
                "modules_cached": report.modules_cached,
                "modules_compiled": report.modules_compiled,
                "config_digest": report.config_digest,
                "elapsed_ms": elapsed_ms,
            }))?
        );
    } else {
        println!(
            "[turbo-lean] SEED-OLEANS ({} modules: {} reused, {} cached, {} compiled in {} ms)",
            report.modules_total,
            report.modules_up_to_date_reused,
            report.modules_cached,
            report.modules_compiled,
            elapsed_ms,
        );
    }
    Ok(())
}
#[cfg(test)]
pub(crate) fn seed_verified_fresh_modules_into_disposable_snapshot(
    src_cfg: &ProjectConfig,
    dst_project: &Path,
    targets: &[String],
) -> Result<()> {
    let _ = seed_verified_fresh_modules_into_disposable_snapshot_with_count(
        src_cfg,
        dst_project,
        targets,
    )?;
    Ok(())
}

#[cfg(test)]
pub(crate) fn seed_verified_fresh_modules_into_disposable_snapshot_with_count(
    src_cfg: &ProjectConfig,
    dst_project: &Path,
    targets: &[String],
) -> Result<usize> {
    seed_verified_fresh_modules_into_disposable_snapshot_with_diag(src_cfg, dst_project, targets)
        .map(|(n, _)| n)
}

pub(crate) const LEAN_OUTPUTS: &[&str] = &[
    "olean", "olean.hash", "olean.server", "olean.server.hash", "olean.private", "olean.private.hash",
    "ilean", "ilean.hash", "ir", "ir.hash", "ir.sig", "ir.sig.hash", "trace",
];

fn root_output_dirs(cfg: &ProjectConfig) -> (PathBuf, PathBuf) {
    let build = cfg.root_pkg.build_root();
    (build.join(&cfg.root_pkg.lean_lib_dir), build.join(&cfg.root_pkg.ir_dir))
}

pub(crate) fn seed_verified_fresh_modules_into_disposable_snapshot_with_diag(
    src_cfg: &ProjectConfig,
    dst_project: &Path,
    targets: &[String],
) -> Result<(usize, Option<String>)> {
    let dst_cfg = resolve_project_config_with_trust(dst_project, false)?;
    if dst_cfg.lean_githash != src_cfg.lean_githash
        || dst_cfg.toolchain != src_cfg.toolchain
        || dst_cfg.canonical_config_digest != src_cfg.canonical_config_digest
    {
        return Ok((
            0,
            Some(format!(
                "config_mismatch(githash_eq={}, tc_eq={}, canon_eq={})",
                dst_cfg.lean_githash == src_cfg.lean_githash,
                dst_cfg.toolchain == src_cfg.toolchain,
                dst_cfg.canonical_config_digest == src_cfg.canonical_config_digest
            )),
        ));
    }
    let dst_dag = build_module_dag_for_trusted_statement(&dst_cfg, targets)?;
    let tainted_mods = compute_executed_elab_host_effect_modules(&dst_cfg, &dst_dag);
    let (src_root_lib, src_root_ir) = root_output_dirs(src_cfg);
    let (dst_root_lib, dst_root_ir) = root_output_dirs(&dst_cfg);
    let expected_lean_gh_h = format!("{:016x}", lake_hash_bytes(dst_cfg.lean_githash.as_bytes()));
    let mut exp_memo: HashMap<(String, bool), LakeModuleExportInfo> = HashMap::new();
    let mut dirty_mods: HashSet<String> = HashSet::new();
    let mut seeded_count = 0usize;
    let mut first_skip_reason: Option<String> = None;
    let mut note_skip = |m: &str, why: String| {
        if first_skip_reason.is_none() {
            first_skip_reason = Some(format!("{m}:{why}"));
        }
    };
    let copy_artifact = |src_p: &Path, dst_p: &Path| -> Result<()> {
        if let Some(parent) = dst_p.parent() {
            fs::create_dir_all(parent)?;
        }
        if dst_p.symlink_metadata().is_err() {
            let target = src_p.canonicalize().unwrap_or_else(|_| src_p.to_path_buf());
            fs::copy(&target, dst_p)?;
        }
        Ok(())
    };
    for wave in &dst_dag.waves {
        for mod_name in wave {
            let Some(node) = dst_dag.nodes.get(mod_name) else {
                dirty_mods.insert(mod_name.clone());
                continue;
            };
            if !node.is_root_pkg {
                continue;
            }
            if node.direct_dag_deps.iter().any(|d| dirty_mods.contains(d)) {
                dirty_mods.insert(mod_name.clone());
                continue;
            }
            let Ok(dst_src_raw) = fs::read_to_string(&node.src_path) else {
                note_skip(mod_name, "unreadable_dst_src".to_string());
                dirty_mods.insert(mod_name.clone());
                continue;
            };
            let src_src_path = src_cfg.root_pkg.pkg_root.join(
                node.src_path
                    .strip_prefix(&dst_cfg.root_pkg.pkg_root)
                    .unwrap_or(&node.src_path),
            );
            if fs::read_to_string(&src_src_path).ok().as_deref() != Some(dst_src_raw.as_str()) {
                note_skip(
                    mod_name,
                    format!("src_diff(src_path={})", src_src_path.display()),
                );
                dirty_mods.insert(mod_name.clone());
                continue;
            }
            // The taint set judged the DAG-keyed bytes; bytes that changed since are unjudged.
            if tainted_mods.contains(mod_name)
                || blake3::hash(dst_src_raw.as_bytes()).to_hex().as_str() != node.src_blake3
            {
                note_skip(mod_name, "tainted_elab_host_effects".to_string());
                dirty_mods.insert(mod_name.clone());
                continue;
            }
            let header = parse_header_info(&dst_src_raw);
            if header.header_error.is_some() {
                note_skip(mod_name, "header_error".to_string());
                dirty_mods.insert(mod_name.clone());
                continue;
            }
            let rel_slash = module_name_to_rel_slash(mod_name);
            let src_olean = src_root_lib.join(format!("{}.olean", rel_slash));
            let sidecars_ok = verify_module_lake_sidecars_dep_hash_recomputed_ext(
                &src_olean,
                node.needs_c.then_some(src_root_ir.as_path()),
                &rel_slash,
                &dst_src_raw,
                node.is_module,
                node.needs_c,
                false,
                true,
                !node.needs_c,
            );
            if let Err(err) = sidecars_ok {
                note_skip(mod_name, format!("sidecars_err({err})"));
                dirty_mods.insert(mod_name.clone());
                continue;
            }
            let Ok(tb) = fs::read(src_olean.with_extension("trace")) else {
                dirty_mods.insert(mod_name.clone());
                continue;
            };
            let Ok(tv) = serde_json::from_slice::<serde_json::Value>(&tb) else {
                dirty_mods.insert(mod_name.clone());
                continue;
            };
            let mut import_entries = Vec::new();
            let mut visiting = HashSet::new();
            let mut imp_dirty = false;
            for imp in &header.import_specs {
                if dirty_mods.contains(&imp.module) {
                    imp_dirty = true;
                    break;
                }
                let is_ws_or_pkg = dst_dag.nodes.contains_key(&imp.module)
                    || node
                        .external_olean_deps
                        .iter()
                        .any(|(m, _)| m == &imp.module)
                    || resolve_importable_module_in_package(&dst_cfg.root_pkg, true, &imp.module).is_some()
                    || dst_cfg
                        .dep_pkgs
                        .iter()
                        .any(|dp| resolve_importable_module_in_package(dp, false, &imp.module).is_some());
                if !is_ws_or_pkg {
                    if is_builtin_toolchain_module(
                        &dst_cfg.toolchain_lib_lean,
                        Some(&dst_cfg.lean_githash),
                        &imp.module,
                    ) {
                        continue;
                    }
                    imp_dirty = true;
                    break;
                }
                let Ok(exp_info) = compute_lake_export_info_opts(
                    &dst_cfg,
                    &dst_dag,
                    node,
                    &imp.module,
                    &mut exp_memo,
                    &mut visiting,
                    false,
                ) else {
                    imp_dirty = true;
                    break;
                };
                import_entries.extend(lake_import_trace_entries(node.is_module, imp, &exp_info));
            }
            if imp_dirty {
                dirty_mods.insert(mod_name.clone());
                continue;
            }
            let Some(candidates) = resolve_trace_target_candidates(
                &dst_cfg,
                &node.pkg_root,
                &node.target_name,
                node.is_exe_target,
                &node.module_name,
                node.platform_independent,
                &node.lean_options,
                &node.strong_args,
                &[],
            ) else {
                dirty_mods.insert(mod_name.clone());
                continue;
            };
            if lake_trace_inputs(&tv).is_none() {
                let raw_imp_dynlibs = compute_module_raw_import_dynlibs(&dst_dag, node);
                let actual_dep_h = tv
                    .get("depHash")
                    .and_then(|v| v.as_str())
                    .filter(|s| is_valid_16hex_hash(s))
                    .and_then(|s| u64::from_str_radix(s, 16).ok());
                let src_src_path = src_cfg.root_pkg.pkg_root.join(
                    node.src_path
                        .strip_prefix(&dst_cfg.root_pkg.pkg_root)
                        .unwrap_or(&node.src_path),
                );
                let dst_src_h = lake_hash_text(&dst_src_raw);
                let dep_matched = actual_dep_h.is_some_and(|actual| {
                    candidates.iter().any(|cand| {
                        cand.matchable_by_hash()
                            && compute_expected_lake_module_dep_hash_for_candidate(
                                &dst_cfg,
                                &node.pkg_name,
                                &node.pkg_base_name,
                                cand,
                                &node.module_name,
                                node.is_module,
                                &src_src_path,
                                dst_src_h,
                                import_entries.clone(),
                                &raw_imp_dynlibs,
                            ) == Some(actual)
                    })
                });
                if !dep_matched {
                    dirty_mods.insert(mod_name.clone());
                    continue;
                }
            } else {
                let nested = lake_trace_uses_nested_mod_deps(&dst_cfg.toolchain);
                let expected_is_mod_h = format!(
                    "{:016x}",
                    lake_mix_hash(LAKE_NIL_HASH, if node.is_module { 11 } else { 13 })
                );
                let base_pkg_name = if node.pkg_base_name.is_empty() {
                    &node.pkg_name
                } else {
                    &node.pkg_base_name
                };
                let pkg_base_ident =
                    lake_module_ident(base_pkg_name).unwrap_or_else(|_| base_pkg_name.clone());
                let actual_extra_ptr = if nested {
                    "/inputs/0/1/0/1/0/1"
                } else {
                    "/inputs/0/1/0/1"
                };
                let Some(actual_extra_h) = tv
                    .pointer(actual_extra_ptr)
                    .and_then(|v| lake_input_hash(v).ok())
                else {
                    dirty_mods.insert(mod_name.clone());
                    continue;
                };
                let cand_matched = candidates.iter().any(|cand| {
                    if !cand.matchable_by_hash() {
                        return false;
                    }
                    let Some(base_idx) = verify_full_lake_trace_platform_entry(
                        &dst_cfg,
                        &tv,
                        nested,
                        cand.platform_independent,
                    ) else {
                        return false;
                    };
                    if tv
                        .pointer(&format!("/inputs/{}/1", base_idx))
                        .and_then(|v| v.as_str())
                        != Some(expected_lean_gh_h.as_str())
                    {
                        return false;
                    }
                    if tv
                        .pointer(&format!("/inputs/{}/0", base_idx + 2))
                        .and_then(|v| v.as_str())
                        != Some("options")
                        || tv
                            .pointer(&format!("/inputs/{}/1", base_idx + 2))
                            .is_none_or(|v| !verify_trace_options_value(&cand.lean_options, v))
                    {
                        return false;
                    }
                    if tv
                        .pointer(&format!("/inputs/{}/1", base_idx + 3))
                        .and_then(|v| v.as_str())
                        != Some(expected_is_mod_h.as_str())
                    {
                        return false;
                    }
                    let expected_lean_args_h = format!(
                        "{:016x}",
                        cand.strong_args.iter().fold(LAKE_NIL_HASH, |acc, a| {
                            lake_mix_hash(acc, lake_hash_bytes(a.as_bytes()))
                        })
                    );
                    if tv
                        .pointer(&format!("/inputs/{}/1", base_idx + 6))
                        .and_then(|v| v.as_str())
                        != Some(expected_lean_args_h.as_str())
                    {
                        return false;
                    }
                    expected_extra_dep_hash_for_candidate(&pkg_base_ident, cand)
                        == Some(actual_extra_h)
                });
                if !cand_matched {
                    dirty_mods.insert(mod_name.clone());
                    continue;
                }
                let expected_imps_val = if import_entries.is_empty() {
                    serde_json::json!("00000000000006bb")
                } else {
                    serde_json::Value::Array(import_entries)
                };
                let expected_imps_h = lake_input_hash(&expected_imps_val).ok();
                let actual_imps_h = recorded_trace_imports_hash(&tv);
                if expected_imps_h.is_none() || expected_imps_h != actual_imps_h {
                    dirty_mods.insert(mod_name.clone());
                    continue;
                }
            }
            let dst_olean = dst_root_lib.join(format!("{rel_slash}.olean"));
            let newly_seeded = dst_olean.symlink_metadata().is_err();
            for suffix in LEAN_OUTPUTS {
                let s = src_root_lib.join(format!("{rel_slash}.{suffix}"));
                if s.is_file() {
                    let d = dst_root_lib.join(format!("{rel_slash}.{suffix}"));
                    copy_artifact(&s, &d)?;
                }
            }
            if node.needs_c {
                for suffix in [".c", ".c.hash"] {
                    let s = src_root_ir.join(format!("{rel_slash}{suffix}"));
                    if s.is_file() {
                        let d = dst_root_ir.join(format!("{rel_slash}{suffix}"));
                        copy_artifact(&s, &d)?;
                    }
                }
            }
            if newly_seeded && dst_olean.is_file() {
                seeded_count += 1;
            }
        }
    }
    Ok((seeded_count, first_skip_reason))
}

/// A warm DAG may flatten a dependency into oleans. Reconstruct the native
/// graph from source before deriving any library identities or load order.
fn native_posture_sources(cfg: &ProjectConfig, warm: &ModuleDag) -> Result<Option<ModuleDag>> {
    anyhow::ensure!(!cfg.is_untrusted, "Trusted posture overlay required");
    let packages = || std::iter::once(&cfg.root_pkg).chain(&cfg.dep_pkgs);
    if !packages().any(|pkg| {
        pkg.precompile_modules || pkg.libs.iter().any(|l| l.precompile_modules == Some(true))
    }) && warm.shared_libs.is_empty()
        && !warm
            .nodes
            .values()
            .any(|n| n.needs_dynlib || n.precompile_modules)
    {
        return Ok(None);
    }
    let source = build_posture_source_dag(cfg)?;
    // Expansion may supply hidden dependencies but cannot discard a known
    // provider, change its role, or reverse its original load or link order.
    fn retained<T: PartialEq>(old: Vec<T>, new: Vec<T>) -> bool {
        let mut expanded = new.iter();
        old.iter().all(|item| expanded.any(|next| next == item))
    }
    for old in &warm.shared_libs {
        let new = source
            .shared_libs
            .iter()
            .find(|s| s.pkg_root == old.pkg_root && s.lib_name == old.lib_name)
            .context("Lost posture shared library")?;
        anyhow::ensure!(
            new.path == old.path
                && new.is_plugin == old.is_plugin
                && retained(old.local_modules.clone(), new.local_modules.clone())
                && retained(
                    compute_shared_lib_link_libs(warm, old),
                    compute_shared_lib_link_libs(&source, new)
                ),
            "Changed shared posture provider {}",
            old.lib_name
        );
    }
    for (name, old) in &warm.nodes {
        let new = source.nodes.get(name).context("Lost posture source")?;
        anyhow::ensure!(
            new.pkg_root == old.pkg_root
                && new.src_path == old.src_path
                && new.olean_path == old.olean_path
                && new.target_name == old.target_name
                && new.precompile_modules == old.precompile_modules,
            "Changed posture provider for {name}"
        );
        let before = compute_module_raw_import_dynlibs(warm, old);
        let after = compute_module_raw_import_dynlibs(&source, new);
        anyhow::ensure!(
            retained(
                mk_load_order_paths(warm, &before)?,
                mk_load_order_paths(&source, &after)?
            ) && retained(before, after)
                && (!old.needs_dynlib
                    || (new.needs_dynlib
                        && retained(
                            compute_module_dynlib_link_libs(warm, old),
                            compute_module_dynlib_link_libs(&source, new),
                        ))),
            "Lost native posture input for {name}"
        );
        for (dep, path) in &old.external_olean_deps {
            anyhow::ensure!(
                source.nodes.get(dep).is_some_and(|n| n.olean_path == *path),
                "Cannot expand posture provider {dep} from {}",
                path.display()
            );
        }
    }
    Ok(Some(source))
}

pub(crate) struct NativeCiPlan {
    pub digest: blake3::Hash,
    setups: BTreeMap<String, blake3::Hash>,
}

impl NativeCiPlan {
    // Match by destination and content, never by the manifest's kind alone.
    pub(crate) fn check_setups(&self, outputs: &[BlobEntry]) -> Result<()> {
        let mut seen = BTreeSet::new();
        for entry in outputs {
            let path = &entry.rel_path;
            if entry.kind == "setup_json" || path.ends_with(".setup.json") {
                anyhow::ensure!(
                    seen.insert(path)
                        && self.setups.get(path).is_some_and(|expected| {
                            expected.to_hex().as_str() == entry.blob_hash
                        }),
                    "Unexpected native CI setup at {path}"
                );
            }
        }
        anyhow::ensure!(
            seen.len() == self.setups.len(),
            "Incomplete native CI setups"
        );
        Ok(())
    }
}

#[test]
fn native_ci_checks_the_complete_destination_setup_set() {
    let entry = |path: &str, data: &[u8]| BlobEntry {
        blob_hash: blake3::hash(data).to_hex().to_string(),
        kind: "setup_json".into(),
        size_bytes: data.len() as u64,
        rel_path: path.into(),
    };
    let app = entry("ir/App.setup.json", b"local importArts");
    let dep = entry("dep/ir/M.setup.json", b"local plugins");
    let plan = NativeCiPlan {
        digest: blake3::hash(b"plan"),
        setups: BTreeMap::from([
            (app.rel_path.clone(), blake3::hash(b"local importArts")),
            (dep.rel_path.clone(), blake3::hash(b"local plugins")),
        ]),
    };
    let check = |rows: &[BlobEntry]| plan.check_setups(rows).is_ok();
    assert!(check(&[dep.clone(), app.clone()]));
    assert!(!check(&[
        app.clone(),
        entry(&dep.rel_path, b"foreign plugins")
    ]));
    assert!(!check(&[
        dep.clone(),
        entry(&app.rel_path, b"foreign importArts")
    ]));
    assert!(!check(std::slice::from_ref(&app)));
    assert!(!check(&[dep.clone(), app.clone(), app.clone()]));
    let mut extra = entry("ir/Other.setup.json", b"unowned");
    extra.kind = "trace".into();
    assert!(!check(&[dep, app, extra]));
}

/// Full native actions install more than the receipt scope. Bind the same
/// source graph used by posture replay, including the order of imports.
pub(crate) fn native_ci_plan(
    cfg: &ProjectConfig,
    warm: &ModuleDag,
) -> Result<Option<NativeCiPlan>> {
    let Some(source) = native_posture_sources(cfg, warm)? else {
        return Ok(None);
    };
    let mut h = blake3::Hasher::new();
    let mut setups = BTreeMap::new();
    for (name, node) in &source.nodes {
        let rel = node
            .src_path
            .strip_prefix(&node.pkg_root)?
            .to_str()
            .context("Non-UTF8 native CI source")?;
        for field in [
            name.as_str(),
            &node.pkg_base_name,
            &node.pkg_name,
            &node.pkg_config_digest,
            &node.target_name,
            rel,
        ] {
            update_hasher_lp(&mut h, field.as_bytes());
        }
        let hash = blake3::hash(&fs::read(&node.src_path)?);
        anyhow::ensure!(
            hash.to_hex().as_str() == node.src_blake3,
            "Native CI source changed during planning: {name}"
        );
        h.update(hash.as_bytes());

        // Setup is installed verbatim. Bind the actual destination generator's
        // importArts, dynlibs and ordered plugins, including dependency setups.
        let setup = module_setup_json_path(node);
        // Out-of-tree builds already bypass full caching. An absolute
        // destination cannot match any valid project-relative manifest.
        let path = setup
            .strip_prefix(&cfg.root_pkg.pkg_root)
            .unwrap_or(&setup)
            .to_str()
            .context("Non-UTF8 native CI setup")?
            .replace('\\', "/");
        let bytes = serde_json::to_vec(&build_setup_json(cfg, &source, node, None, None)?)?;
        let expected = blake3::hash(&bytes);
        update_hasher_lp(&mut h, path.as_bytes());
        h.update(expected.as_bytes());
        anyhow::ensure!(
            setups.insert(path, expected).is_none(),
            "Duplicate native CI setup"
        );
    }
    Ok(Some(NativeCiPlan {
        digest: h.finalize(),
        setups,
    }))
}

// Keep the package identity used for cwd, manifest policy and native lookups.
// Only staging and publication need a separate root. The caller has
// already redirected the node's output paths into this overlay.
fn compile_overlay_module(
    cfg: &ProjectConfig,
    dag: &ModuleDag,
    node: &ModuleNode,
    lp: &str,
    ld: &str,
    root: &Path,
) -> Result<()> {
    // Overlay (posture) recompiles hash no `local-policy-v1` identity: narrow parent-env scrub.
    let staged = compile_single_module_staged_with_priority(
        cfg, dag, node, root, lp, ld, false, None, true, 1, false, false, None,
    )?;
    // Publication and rollback both constrain filesystem operations to
    // pkg_root. Never feed this storage-only copy back into the DAG or Lean.
    let mut publication = node.clone();
    publication.pkg_root = root.to_path_buf();
    publish_staged_module_compile_output(&publication, staged)?;
    Ok(())
}

pub(crate) fn compile_posture_overlay(
    cfg: &ProjectConfig,
    warm: &ModuleDag,
    dirty: &[String],
    root: &Path,
) -> Result<PathBuf> {
    let Some(source) = native_posture_sources(cfg, warm)? else {
        return compile_overlay_modules(cfg, warm, dirty, root, true);
    };
    let packages = || std::iter::once(&cfg.root_pkg).chain(&cfg.dep_pkgs);
    let (_, _, _, _, custom_cc) = lake_cc_and_flags(cfg)?;
    anyhow::ensure!(
        !custom_cc && packages().all(|p| p.extern_libs.is_empty()),
        "Native posture overlay requires bundled compiler and no external archives"
    );

    // Retain original package roots for DAG lookups and Lean compilation.
    let lib = root.join("lib/lean");
    let ir = root.join("ir");
    fs::create_dir_all(&lib)?;
    fs::create_dir_all(&ir)?;
    let mut private = source.clone();
    let mut paths = BTreeMap::new();
    let mut destinations = BTreeSet::new();
    let mut register = |old: PathBuf, new: PathBuf| -> Result<()> {
        anyhow::ensure!(
            old.file_name() == new.file_name()
                && new.parent() == Some(&lib)
                && destinations.insert(new.clone())
                && paths.insert(old, new).is_none(),
            "Ambiguous native posture output"
        );
        Ok(())
    };
    for (name, node) in &mut private.nodes {
        anyhow::ensure!(
            node.external_olean_deps.is_empty(),
            "Opaque native posture input for {name}"
        );
        let rel = module_name_to_rel_slash(name);
        let suffix = format!("{rel}.olean");
        anyhow::ensure!(
            crate::materialize_plan::is_safe_rel_path(&suffix),
            "Invalid overlay module {name}"
        );
        node.olean_path = lib.join(suffix);
        node.ilean_path = lib.join(format!("{rel}.ilean"));
        node.c_path = ir.join(format!("{rel}.c"));
        if node.needs_dynlib {
            register(
                module_dynlib_so_path(&source.nodes[name]).context("Missing plugin")?,
                module_dynlib_so_path(node).context("Missing private plugin")?,
            )?;
        }
    }
    for sl in &mut private.shared_libs {
        let dst = lib.join(sl.path.file_name().context("Missing shared library name")?);
        register(sl.path.clone(), dst.clone())?;
        sl.path = dst;
    }
    let relocate = |p: &PathBuf| {
        paths
            .get(p)
            .cloned()
            .with_context(|| format!("Unbound native input {}", p.display()))
    };
    let mapped = |ps: Vec<PathBuf>| ps.iter().map(relocate).collect::<Result<Vec<_>>>();
    let lp = format!("{}:{}", lib.display(), cfg.toolchain_lib_lean.display());
    let ld = format!("{lp}:{}", cfg.toolchain_lib.display());
    let mut built = BTreeSet::new();
    let mut objects = BTreeMap::new();
    for name in &source.topological_order {
        let original = &source.nodes[name];
        let node = &private.nodes[name];
        let raw = compute_module_raw_import_dynlibs(&source, original);
        let redirected = compute_module_raw_import_dynlibs(&private, node);
        anyhow::ensure!(
            mapped(raw.clone())? == redirected,
            "Changed native imports for {name}"
        );
        let order = mk_load_order_paths(&source, &raw)?;
        let expected = order
            .iter()
            .map(|(p, plugin)| Ok((relocate(p)?, *plugin)))
            .collect::<Result<Vec<_>>>()?;
        anyhow::ensure!(
            expected == mk_load_order_paths(&private, &redirected)?
                && redirected
                    .iter()
                    .all(|p| expected.iter().any(|(q, _)| q == p)),
            "Changed native load order for {name}"
        );

        // Link on demand, in dependency order. Only objects produced in this
        // overlay may supply a module plugin or a whole shared library.
        for ((path, _), (dst, _)) in order.iter().zip(&expected) {
            if built.contains(dst) {
                continue;
            }
            let (members, links, private_links) =
                if let Some(i) = source.shared_libs.iter().position(|sl| sl.path == *path) {
                    let sl = &source.shared_libs[i];
                    (
                        sl.local_modules.clone(),
                        compute_shared_lib_link_libs(&source, sl),
                        compute_shared_lib_link_libs(&private, &private.shared_libs[i]),
                    )
                } else {
                    let provider = source
                        .nodes
                        .values()
                        .find(|n| n.needs_dynlib && module_dynlib_so_path(n).as_ref() == Some(path))
                        .context("Missing posture plugin provider")?;
                    (
                        vec![provider.module_name.clone()],
                        compute_module_dynlib_link_libs(&source, provider),
                        compute_module_dynlib_link_libs(
                            &private,
                            &private.nodes[&provider.module_name],
                        ),
                    )
                };
            anyhow::ensure!(
                mapped(links)? == private_links && private_links.iter().all(|p| built.contains(p)),
                "Missing or changed posture link inputs for {}",
                path.display()
            );
            let objs = members
                .iter()
                .map(|m| {
                    objects
                        .get(m)
                        .cloned()
                        .with_context(|| format!("Missing fresh object for {m}"))
                })
                .collect::<Result<Vec<_>>>()?;
            anyhow::ensure!(
                !objs.is_empty() && !dst.exists(),
                "Invalid posture output {}",
                dst.display()
            );
            build_shared_object(cfg, &private, dst, &objs, &private_links)?;
            built.insert(dst.clone());
        }
        compile_overlay_module(cfg, &private, node, &lp, &ld, root)?;
        if node.needs_co_export {
            objects.insert(name.clone(), build_module_co_export(cfg, node)?);
        }
    }
    Ok(lib)
}

/// Compile `dirty_mods` (already in topological wave order) into `overlay_root/{lib/lean,ir}`
/// after seeding fresh non-dirty root-package artifacts so `overlay_lib_dir/<pkg>/` never shadows
/// sibling `.lake/build` modules under Lean's package-root `findOLean` rule, without mutating
/// `.lake/build`, returning `overlay_lib_dir`.
pub(crate) fn compile_overlay_modules_direct(
    cfg: &ProjectConfig,
    dag: &ModuleDag,
    dirty_mods: &[String],
    overlay_root: &Path,
) -> Result<PathBuf> {
    compile_overlay_modules(cfg, dag, dirty_mods, overlay_root, false)
}

fn compile_overlay_modules(
    cfg: &ProjectConfig,
    dag: &ModuleDag,
    dirty_mods: &[String],
    overlay_root: &Path,
    posture: bool,
) -> Result<PathBuf> {
    let overlay_lib_dir = overlay_root.join("lib/lean");
    let overlay_ir_dir = overlay_root.join("ir");
    fs::create_dir_all(&overlay_lib_dir)?;
    fs::create_dir_all(&overlay_ir_dir)?;
    let dirty_set: HashSet<&str> = dirty_mods.iter().map(String::as_str).collect();
    let dag_top_roots: HashSet<String> = dag
        .nodes
        .keys()
        .map(|m| module_first_rel_segment(m))
        .collect();
    let mut overlay_dag = dag.clone();
    let seed_olean_into_overlay = |mod_name: &str, src_olean: &Path| -> Result<PathBuf> {
        let rel_slash = module_name_to_rel_slash(mod_name);
        let dst_olean = overlay_lib_dir.join(format!("{rel_slash}.olean"));
        for (_, src_art) in olean_artifact_paths(src_olean) {
            if src_art.is_file() {
                let Some(file_name) = src_art.file_name() else {
                    continue;
                };
                let dst_art = dst_olean
                    .parent()
                    .map(|p| p.join(file_name))
                    .unwrap_or_else(|| overlay_lib_dir.join(file_name));
                if let Some(parent) = dst_art.parent() {
                    fs::create_dir_all(parent)?;
                }
                if !dst_art.exists() {
                    crate::zygote::copy_file_reflink(&src_art, &dst_art)?;
                }
            }
        }
        Ok(dst_olean)
    };
    for (mod_name, orig_node) in &dag.nodes {
        // Seed any sibling `external_olean_deps` sharing a top-level package root with `dag.nodes`
        // (e.g. `DepPkg.Z` when `DepPkg.A` is in `dag.nodes`) so creating `overlay_lib_dir/DepPkg/`
        // never shadows those sibling `.olean`s under Lean's package-root `findOLean` rule.
        for (ext_mod, ext_path) in &orig_node.external_olean_deps {
            if dag_top_roots.contains(&module_first_rel_segment(ext_mod))
                && !dag.nodes.contains_key(ext_mod)
                && ext_path.is_file()
            {
                let _ = seed_olean_into_overlay(ext_mod, ext_path)?;
            }
        }
        if dirty_set.contains(mod_name.as_str()) {
            continue;
        }
        let rel_slash = module_name_to_rel_slash(mod_name);
        let dst_olean = seed_olean_into_overlay(mod_name, &orig_node.olean_path)?;
        let mut seeded_node = orig_node.clone();
        if !posture {
            seeded_node.pkg_root = overlay_root.to_path_buf();
        }
        seeded_node.olean_path = dst_olean;
        seeded_node.ilean_path = overlay_lib_dir.join(format!("{rel_slash}.ilean"));
        overlay_dag.nodes.insert(mod_name.clone(), seeded_node);
    }
    let (base_lp, ld_lp) = build_lean_search_path(cfg, true);
    let overlay_lp = format!("{}:{}", overlay_lib_dir.display(), base_lp);
    for mod_name in dirty_mods {
        let orig_node = overlay_dag
            .nodes
            .get(mod_name)
            .ok_or_else(|| anyhow::anyhow!("Overlay module `{}` missing from DAG", mod_name))?
            .clone();
        let rel_slash = module_name_to_rel_slash(mod_name);
        let mut node = orig_node;
        if !posture {
            node.pkg_root = overlay_root.to_path_buf();
        }
        node.olean_path = overlay_lib_dir.join(format!("{}.olean", rel_slash));
        node.ilean_path = overlay_lib_dir.join(format!("{}.ilean", rel_slash));
        node.c_path = overlay_ir_dir.join(format!("{}.c", rel_slash));
        overlay_dag.nodes.insert(mod_name.clone(), node);
    }
    let worker_cap = std::env::var("TURBO_LEAN_JOBS")
        .ok()
        .and_then(|s| s.trim().parse::<usize>().ok())
        .filter(|&n| n > 0)
        .unwrap_or_else(|| {
            std::thread::available_parallelism()
                .map(|n| n.get())
                .unwrap_or(2)
        })
        .clamp(1, 4);
    let mut compiled_in_waves: HashSet<&str> = HashSet::new();
    for wave in &dag.waves {
        let wave_dirty: Vec<&String> = wave
            .iter()
            .filter(|m| dirty_set.contains(m.as_str()))
            .collect();
        if wave_dirty.is_empty() {
            continue;
        }
        for m in &wave_dirty {
            compiled_in_waves.insert(m.as_str());
        }
        if worker_cap <= 1 || wave_dirty.len() == 1 {
            for mod_name in wave_dirty {
                let node = &overlay_dag.nodes[mod_name];
                compile_overlay_module(cfg, &overlay_dag, node, &overlay_lp, &ld_lp, overlay_root)?;
            }
        } else {
            let next_idx = std::sync::atomic::AtomicUsize::new(0);
            let first_err: Mutex<Option<anyhow::Error>> = Mutex::new(None);
            let n_workers = worker_cap.min(wave_dirty.len());
            std::thread::scope(|s| {
                for _ in 0..n_workers {
                    s.spawn(|| loop {
                        if first_err.lock().unwrap().is_some() {
                            break;
                        }
                        let idx = next_idx.fetch_add(1, Ordering::Relaxed);
                        if idx >= wave_dirty.len() {
                            break;
                        }
                        let mod_name = wave_dirty[idx];
                        let node = &overlay_dag.nodes[mod_name];
                        if let Err(e) = compile_overlay_module(
                            cfg,
                            &overlay_dag,
                            node,
                            &overlay_lp,
                            &ld_lp,
                            overlay_root,
                        ) {
                            let mut guard = first_err.lock().unwrap();
                            if guard.is_none() {
                                *guard = Some(e);
                            }
                            break;
                        }
                    });
                }
            });
            if let Some(err) = first_err.into_inner().unwrap() {
                return Err(err);
            }
        }
    }
    for mod_name in dirty_mods {
        if !compiled_in_waves.contains(mod_name.as_str()) {
            let node = &overlay_dag.nodes[mod_name];
            compile_overlay_module(cfg, &overlay_dag, node, &overlay_lp, &ld_lp, overlay_root)?;
        }
    }
    Ok(overlay_lib_dir)
}

pub(crate) fn compile_disposable_snapshot_dirty_modules_direct(
    cfg: &ProjectConfig,
    dag: &ModuleDag,
    dirty_mods: &[String],
) -> Result<()> {
    let (root_lib_lean, root_ir_dir) = root_output_dirs(cfg);
    fs::create_dir_all(&root_lib_lean)?;
    fs::create_dir_all(&root_ir_dir)?;
    let (lean_lp, ld_lp) = build_lean_search_path(cfg, false);
    for mod_name in dirty_mods {
        let node = dag
            .nodes
            .get(mod_name)
            .ok_or_else(|| anyhow::anyhow!("Snapshot module `{}` missing from DAG", mod_name))?;
        let rel_slash = module_name_to_rel_slash(mod_name);
        for suffix in LEAN_OUTPUTS {
            let p = root_lib_lean.join(format!("{rel_slash}.{suffix}"));
            if p.symlink_metadata().is_ok() {
                let _ = fs::remove_file(&p);
            }
        }
        for suffix in [".c", ".c.hash"] {
            let p = root_ir_dir.join(format!("{rel_slash}{suffix}"));
            if p.symlink_metadata().is_ok() {
                let _ = fs::remove_file(&p);
            }
        }
        let staged =
            compile_single_module_staged(cfg, dag, node, &lean_lp, &ld_lp, false, None, true, 1)?;
        let _ = publish_staged_module_compile_output(node, staged)?;
    }
    Ok(())
}

/// Which planned module outputs to visit. Preflight runs before any write and
/// includes stale files that cleanup may remove; Stage lists produced files;
/// Restore lists produced facets that may be absent from a clean checkout.
pub(crate) enum OutputPass {
    Preflight,
    Stage,
    Restore,
}

pub(crate) fn visit_module_outputs(
    dag: &ModuleDag, project: &Path, pass: OutputPass, mut visit: impl FnMut(&Path, PathBuf) -> Result<()>,
) -> Result<()> {
    let preflight = matches!(pass, OutputPass::Preflight);
    let include = |p: &Path| !matches!(pass, OutputPass::Stage) || p.is_file();
    let mut emit = |root: &Path, path: &Path, suffixes: &[&str]| -> Result<()> {
        for suffix in suffixes {
            let mut file = path.as_os_str().to_owned();
            file.push(suffix);
            visit(root, file.into())?;
        }
        Ok(())
    };
    let mut manifests = HashSet::new();
    let mut shared = Vec::new();
    for n in dag.nodes.values().filter(|n| n.pkg_root.starts_with(project)) {
        let root = &n.pkg_root;
        if manifests.insert(root) {
            emit(root, &root.join(".lake/build/.turbo_verified_sources.json"), &[""])?;
        }
        // Preflight's refresh inventory below already includes every LEAN_OUTPUTS
        // suffix. Keep both inventories if a node carries a different output path.
        let refresh_rel = preflight.then(|| module_name_to_rel_slash(&n.module_name));
        if !refresh_rel.as_ref().is_some_and(|rel| {
            n.build_lib_lean_dir.join(format!("{rel}.olean")).as_os_str() == n.olean_path.as_os_str()
        }) {
            for ext in LEAN_OUTPUTS {
                emit(root, &n.olean_path.with_extension(ext), &[""])?;
            }
        }
        // A handwritten C file beside the sources is never staged for a module that emits none.
        if n.needs_c || preflight {
            emit(root, &n.c_path, &["", ".hash"])?;
            let obj = module_co_export_path(n);
            if include(&obj) { emit(root, &obj, &["", ".hash", ".trace"])?; }
        }
        if let Some(rel) = refresh_rel {
            crate::lake_build::visit_refresh_artifacts(&n.build_lib_lean_dir, &n.build_ir_dir, &rel, |p| emit(root, &p, &[""]))?;
            for (_, file) in olean_artifact_paths(&n.olean_path) { emit(root, &file, &[".trace"])?; }
            emit(root, &n.c_path, &[".trace"])?;
            for path in [n.c_path.with_extension("ltar"), n.c_path.with_extension("bc"), module_co_noexport_path(n), n.ilean_path.clone()] {
                emit(root, &path, &["", ".hash", ".trace"])?;
            }
        }
        let setup = module_setup_json_path(n);
        if include(&setup) { emit(root, &setup, &[""])?; }
        if let Some(path) = module_dynlib_so_path(n) { shared.push((root, path)); }
    }
    shared.extend(dag.shared_libs.iter().map(|sl| (&sl.pkg_root, sl.path.clone())));
    for (root, path) in shared {
        if root.starts_with(project) && include(&path) {
            emit(root, &path, &["", ".hash"])?;
            emit(root, &path.with_extension("trace"), &[""])?;
            if preflight { emit(root, &path, &[".trace", ".rsp"])?; }
        }
    }
    Ok(())
}

pub(super) fn collect_module_artifact_paths(node: &ModuleNode) -> Vec<(&'static str, PathBuf)> {
    let mut list = vec![
        ("olean", node.olean_path.clone()),
        ("ilean", node.ilean_path.clone()),
    ];
    let srv = PathBuf::from(format!("{}.server", node.olean_path.display()));
    if srv.is_file() {
        list.push(("olean_server", srv));
    }
    let prv = PathBuf::from(format!("{}.private", node.olean_path.display()));
    if prv.is_file() {
        list.push(("olean_private", prv));
    }
    let ir = node.olean_path.with_extension("ir");
    if ir.is_file() {
        list.push(("ir", ir));
    }
    let ir_sig = PathBuf::from(format!(
        "{}.sig",
        node.olean_path.with_extension("ir").display()
    ));
    if ir_sig.is_file() {
        list.push(("ir_sig", ir_sig));
    }
    if node.needs_c && node.c_path.is_file() {
        list.push(("c", node.c_path.clone()));
    }
    list
}
pub(super) fn is_regular_nonempty_file(p: &Path) -> bool {
    let Ok(sym) = fs::symlink_metadata(p) else {
        return false;
    };
    !sym.file_type().is_symlink() && sym.file_type().is_file() && sym.len() > 0
}

pub(super) fn has_no_symlink_at(p: &Path) -> bool {
    match fs::symlink_metadata(p) {
        Ok(sym) => !sym.file_type().is_symlink(),
        Err(_) => true,
    }
}

pub(super) fn validate_materialized_module_artifacts(node: &ModuleNode, preserve_lake: bool) -> bool {
    let srv_path = PathBuf::from(format!("{}.server", node.olean_path.display()));
    let priv_path = PathBuf::from(format!("{}.private", node.olean_path.display()));
    let ir_path = node.olean_path.with_extension("ir");
    let ir_sig_path = PathBuf::from(format!("{}.sig", ir_path.display()));
    let ltar_path = node.c_path.with_extension("ltar");
    let bc_path = node.c_path.with_extension("bc");
    let ltar_hash_path = PathBuf::from(format!("{}.hash", ltar_path.display()));
    let bc_hash_path = PathBuf::from(format!("{}.hash", bc_path.display()));
    let path_exists_any = |p: &Path| fs::symlink_metadata(p).is_ok();
    if !has_no_symlink_at(&srv_path)
        || !has_no_symlink_at(&priv_path)
        || !has_no_symlink_at(&ir_path)
        || !has_no_symlink_at(&ir_sig_path)
        || !has_no_symlink_at(&node.c_path)
        || !has_no_symlink_at(&ltar_path)
        || !has_no_symlink_at(&bc_path)
        || !has_no_symlink_at(&ltar_hash_path)
        || !has_no_symlink_at(&bc_hash_path)
        || (!preserve_lake
            && (path_exists_any(&ltar_path)
                || path_exists_any(&bc_path)
                || path_exists_any(&ltar_hash_path)
                || path_exists_any(&bc_hash_path)))
    {
        return false;
    }
    let has_olean = is_regular_nonempty_file(&node.olean_path);
    let has_ilean = is_regular_nonempty_file(&node.ilean_path);
    let has_srv = is_regular_nonempty_file(&srv_path);
    let has_priv = is_regular_nonempty_file(&priv_path);
    let has_c = is_regular_nonempty_file(&node.c_path);
    c_abi::verify_module_artifact_set(
        has_olean,
        has_ilean,
        node.is_module,
        has_srv,
        has_priv,
        node.needs_c,
        has_c,
    )
}

pub(crate) fn module_co_export_path(node: &ModuleNode) -> PathBuf {
    PathBuf::from(format!("{}.o.export", node.c_path.display()))
}

pub(crate) fn module_setup_json_path(node: &ModuleNode) -> PathBuf {
    node.c_path.with_extension("setup.json")
}

pub(crate) fn module_dynlib_so_path(node: &ModuleNode) -> Option<PathBuf> {
    let rel_slash = module_name_to_rel_slash(&node.module_name);
    let suffix = format!("{}.olean", rel_slash);
    let olean_str = node.olean_path.to_string_lossy();
    let base_dir = if let Some(prefix) = olean_str.strip_suffix(&suffix) {
        PathBuf::from(prefix.trim_end_matches('/'))
    } else {
        node.olean_path.parent()?.to_path_buf()
    };
    let stem = lean_mk_module_initialization_stem(&node.module_name, Some(&node.pkg_name));
    let ext = cached_toolchain_shared_lib_ext().unwrap_or(if cfg!(target_os = "macos") {
        "dylib"
    } else if cfg!(target_os = "windows") {
        "dll"
    } else {
        "so"
    });
    Some(base_dir.join(format!("{}.{}", stem, ext)))
}

pub(crate) fn module_co_noexport_path(node: &ModuleNode) -> PathBuf {
    PathBuf::from(format!("{}.o.noexport", node.c_path.display()))
}

pub(super) fn wipe_module_c_object_artifacts(node: &ModuleNode) -> Result<()> {
    for p in [module_co_export_path(node), module_co_noexport_path(node)] {
        crate::db::remove_artifact(&node.pkg_root, &p)?;
        crate::db::remove_artifact(&node.pkg_root, format!("{}.hash", p.display()))?;
        crate::db::remove_artifact(&node.pkg_root, format!("{}.trace", p.display()))?;
    }
    Ok(())
}

pub(super) fn wipe_existing_module_artifacts(node: &ModuleNode) -> Result<()> {
    wipe_existing_module_artifacts_opts(node, false)
}

pub(super) fn wipe_existing_module_artifacts_opts(node: &ModuleNode, preserve_c_obj: bool) -> Result<()> {
    wipe_existing_module_artifacts_except(node, preserve_c_obj, &HashSet::new())
}
pub(super) fn wipe_existing_module_artifacts_except(
    node: &ModuleNode, preserve_c_obj: bool, keep: &HashSet<PathBuf>,
) -> Result<()> {
    clear_search_dir_canonical_memo();
    let srv_path = PathBuf::from(format!("{}.server", node.olean_path.display()));
    let priv_path = PathBuf::from(format!("{}.private", node.olean_path.display()));
    let ir_path = node.olean_path.with_extension("ir");
    let ir_sig_path = PathBuf::from(format!("{}.sig", ir_path.display()));
    let ltar_path = node.c_path.with_extension("ltar");
    let bc_path = node.c_path.with_extension("bc");
    let setup_path = module_setup_json_path(node);
    let slean_marker = node.olean_path.with_extension("turbo_slean_untrusted");
    for p in [&node.olean_path, &node.ilean_path, &srv_path, &priv_path, &ir_path, &ir_sig_path, &node.c_path, &ltar_path, &bc_path] {
        for cand in [p.clone(), PathBuf::from(format!("{}.hash", p.display())), PathBuf::from(format!("{}.trace", p.display()))] {
            if !keep.contains(&cand) { crate::db::remove_artifact(&node.pkg_root, &cand)?; }
        }
    }
    if !preserve_c_obj {
        wipe_module_c_object_artifacts(node)?;
    }
    if let Some(so_path) = module_dynlib_so_path(node) {
        crate::db::remove_artifact(&node.pkg_root, &so_path)?;
        crate::db::remove_artifact(&node.pkg_root, format!("{}.hash", so_path.display()))?;
        crate::db::remove_artifact(&node.pkg_root, format!("{}.trace", so_path.display()))?;
        crate::db::remove_artifact(&node.pkg_root, format!("{}.rsp", so_path.display()))?;
    }
    crate::db::remove_artifact(&node.pkg_root, &setup_path)?;
    crate::db::remove_artifact(&node.pkg_root, node.olean_path.with_extension("trace"))?;
    if !keep.contains(&node.olean_path) {
        crate::db::remove_artifact(&node.pkg_root, &slean_marker)?;
    }
    Ok(())
}

pub fn lake_murmur64a(data: &[u8], seed: u64) -> u64 {
    const M: u64 = 0xc6a4a7935bd1e995;
    const R: u32 = 47;
    let mut h = seed ^ (data.len() as u64).wrapping_mul(M);
    let (chunks, rem) = data.as_chunks::<8>();
    for chunk in chunks {
        let mut k = u64::from_le_bytes(*chunk);
        k = k.wrapping_mul(M);
        k ^= k >> R;
        k = k.wrapping_mul(M);
        h ^= k;
        h = h.wrapping_mul(M);
    }
    if !rem.is_empty() {
        let mut val = 0u64;
        for &b in rem.iter().rev() {
            val = (val << 8) | (b as u64);
        }
        h ^= val;
        h = h.wrapping_mul(M);
    }
    h ^= h >> R;
    h = h.wrapping_mul(M);
    h ^= h >> R;
    h
}

/// Lake's `Hash.nil` (`NilTrace`): the seed every mixed trace folds from, and the hash of an
/// empty job (e.g. a library `extraDep` without `needs`).
pub(crate) const LAKE_NIL_HASH: u64 = 1723;

#[inline]
pub fn lake_mix_hash(h: u64, mut k: u64) -> u64 {
    const M: u64 = 0xc6a4a7935bd1e995;
    k = k.wrapping_mul(M);
    k ^= k >> 47;
    k ^= M;
    (h ^ k).wrapping_mul(M)
}

#[inline]
pub fn lake_hash_bytes(data: &[u8]) -> u64 {
    lake_mix_hash(LAKE_NIL_HASH, lake_murmur64a(data, 11))
}

#[inline]
pub fn lake_hash_text(s: &str) -> u64 {
    if s.as_bytes().contains(&b'\r') {
        lake_hash_bytes(s.replace("\r\n", "\n").as_bytes())
    } else {
        lake_hash_bytes(s.as_bytes())
    }
}

pub fn lake_hash_name(mod_name: &str) -> u64 {
    let name = LeanName::from_str_to_name(mod_name)
        .unwrap_or_else(|_| LeanName::from_strs(module_name_to_rel_slash(mod_name).split('/')));
    lake_mix_hash(LAKE_NIL_HASH, name.lean_hash())
}

pub fn lake_hash_pkg_id(pkg_name: &str) -> u64 {
    lake_mix_hash(
        LAKE_NIL_HASH,
        lake_mix_hash(lake_murmur64a(pkg_name.as_bytes(), 11), 13),
    )
}

pub(super) fn lake_input_hash(val: &serde_json::Value) -> Result<u64> {
    if let Some(s) = val.as_str() {
        if s.len() != 16 || !s.bytes().all(|b| b.is_ascii_hexdigit()) {
            anyhow::bail!("Malformed 16-hex trace input hash `{}`", s);
        }
        return Ok(u64::from_str_radix(s, 16)?);
    }
    if let Some(arr) = val.as_array() {
        let mut h = LAKE_NIL_HASH;
        for item in arr {
            let Some(pair) = item.as_array() else {
                anyhow::bail!("Malformed trace input entry (expected 2-element array)");
            };
            if pair.len() != 2 || !pair[0].is_string() {
                anyhow::bail!("Malformed trace input pair (expected [caption, hash_or_array])");
            }
            h = lake_mix_hash(h, lake_input_hash(&pair[1])?);
        }
        return Ok(h);
    }
    anyhow::bail!("Malformed trace input value (expected hex string or array)")
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct LakeModuleExportInfo {
    pub(crate) arts_trace: u64,
    pub(crate) meta_arts_trace: u64,
    pub(crate) all_arts_trace: u64,
    pub(crate) trans_trace: u64,
    pub(crate) meta_trans_trace: u64,
    pub(crate) all_trans_trace: u64,
    pub(crate) legacy_trans_trace: u64,
}

pub(super) fn verify_and_hash_artifact_bytes(
    artifact_path: &Path,
    check_existing_sidecar: bool,
    require_hash_file: bool,
) -> Result<u64> {
    let Some(ast_checked) = path_regular_stat_sig_nofollow(artifact_path).filter(|s| s.size > 0)
    else {
        anyhow::bail!(
            "Artifact `{}` is missing, empty, or a symlink",
            artifact_path.display()
        );
    };
    let window = current_memo_window();
    let art_stat = Some(ast_checked);
    let hash_path = PathBuf::from(format!("{}.hash", artifact_path.display()));
    let sidecar_stat = if check_existing_sidecar {
        path_regular_stat_sig_nofollow(&hash_path)
    } else {
        None
    };
    let memo = ARTIFACT_LAKE_HASH_MEMO.get_or_init(|| Mutex::new(HashMap::new()));
    if let Some(ast) = art_stat {
        if crate::zygote::dev_records_subsecond_timestamps(&ast)
            && sidecar_stat.is_none_or(|s| crate::zygote::dev_records_subsecond_timestamps(&s))
            && (!require_hash_file || sidecar_stat.is_some())
        {
            if let Ok(g) = memo.lock() {
                if let Some(&(w, cached_ast, cached_sst, cached_h)) = g.get(artifact_path) {
                    if w == window
                        && cached_ast == ast
                        && (!check_existing_sidecar || cached_sst == sidecar_stat)
                    {
                        return Ok(cached_h);
                    }
                }
            }
        }
    }
    let is_olean = artifact_path.extension().and_then(|s| s.to_str()) == Some("olean");
    let allow_shm = !crate::shm_cache::is_untrusted_shm_bypass_active();
    let read_started_ns = crate::zygote::wall_clock_ns();
    // Consult unified per-file hash cache (`file_hash_v1` + in-process memo) before reading the
    // full artifact bytes so warm checks skip re-reading 80+ MB of `.olean` / `.ilean` files.
    let (actual_h, fd_stable, fd_post_opt) = if let Some(ast) = art_stat {
        if let Some(cached) = lookup_cached_artifact_file_hash(artifact_path, ast, false, allow_shm)
        {
            if is_olean && !cached.olean_magic_ok {
                anyhow::bail!(
                    "Artifact `{}` lacks valid Lean 4 .olean header magic",
                    artifact_path.display()
                );
            }
            (cached.lake_hash, true, Some(ast))
        } else {
            let (fd_pre, bytes, fd_post) = read_regular_file_bound_stat(artifact_path)?;
            let magic_ok = bytes.len() >= 32 && bytes.starts_with(b"olean");
            if is_olean && !magic_ok {
                anyhow::bail!(
                    "Artifact `{}` lacks valid Lean 4 .olean header magic",
                    artifact_path.display()
                );
            }
            let lh = lake_hash_bytes(&bytes);
            if fd_pre == fd_post && fd_pre == ast {
                if let Some(canon_bytes) = canon_artifact_path_bytes(artifact_path) {
                    let entry = CachedArtifactFileHash {
                        canon_path_bytes: canon_bytes,
                        stat: fd_post,
                        blake3: *blake3::hash(&bytes).as_bytes(),
                        lake_hash: lh,
                        olean_magic_ok: magic_ok,
                        olean_imports: if is_olean {
                            parse_olean_binary_imports(&bytes)
                        } else {
                            None
                        },
                        sample_key: Some(compute_single_file_sample_key_bytes(&bytes)),
                        epoch: crate::TURBO_LEAN_BUILD_EPOCH.to_string(),
                    };
                    store_cached_artifact_file_hash(artifact_path, entry, read_started_ns, allow_shm);
                }
            }
            (lh, fd_pre == fd_post, Some(fd_post))
        }
    } else {
        let (fd_pre, bytes, fd_post) = read_regular_file_bound_stat(artifact_path)?;
        if is_olean && (bytes.len() < 32 || !bytes.starts_with(b"olean")) {
            anyhow::bail!(
                "Artifact `{}` lacks valid Lean 4 .olean header magic",
                artifact_path.display()
            );
        }
        (lake_hash_bytes(&bytes), fd_pre == fd_post, Some(fd_post))
    };
    let mut sidecar_fd_ok = true;
    if check_existing_sidecar {
        match read_regular_file_bound_stat(&hash_path) {
            Ok((spre, sbytes, spost)) => {
                sidecar_fd_ok = spre == spost && Some(spost) == sidecar_stat;
                let raw = std::str::from_utf8(&sbytes).with_context(|| {
                    format!("Non-UTF8 hash in sidecar `{}`", hash_path.display())
                })?;
                let trimmed = raw.trim();
                // `leantar` stores all-digit <=20-byte `.hash` files as decimal `u64` and unpacks
                // them without leading zeros, turning leading-zero all-digit 16-hex sidecars (e.g.
                // Mathlib's `Commutator.olean.hash`) into 1..=15 hex chars; accept 1..=16 ASCII
                // hex digits and verify exact `u64` equality against `actual_h`.
                if trimmed.is_empty() || trimmed.len() > 16 || !trimmed.bytes().all(|b| b.is_ascii_hexdigit()) {
                    anyhow::bail!("Malformed 1..=16-hex hash in sidecar `{}`", hash_path.display());
                }
                let recorded_h = u64::from_str_radix(trimmed, 16)?;
                if recorded_h != actual_h {
                    anyhow::bail!(
                        "Sidecar hash mismatch for `{}` (recorded {:016x} != actual {:016x})",
                        artifact_path.display(),
                        recorded_h,
                        actual_h
                    );
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                if require_hash_file {
                    anyhow::bail!(
                        "Required dependency hash sidecar `{}` is missing",
                        hash_path.display()
                    );
                }
            }
            Err(e) => return Err(e.into()),
        }
    }
    if fd_stable && sidecar_fd_ok {
        if let (Some(fd_post), Some(post_ast)) =
            (fd_post_opt, path_regular_stat_sig_nofollow(artifact_path))
        {
            let post_sst = if check_existing_sidecar {
                path_regular_stat_sig_nofollow(&hash_path)
            } else {
                None
            };
            if post_ast == fd_post
                && Some(post_ast) == art_stat
                && post_sst == sidecar_stat
                && olean_stat_sig_trusted_at(&post_ast, read_started_ns)
                && post_sst.is_none_or(|s| olean_stat_sig_trusted_at(&s, read_started_ns))
            {
                if let Ok(mut g) = memo.lock() {
                    if current_memo_window() == window {
                        if g.len() >= 131_072 {
                            g.clear();
                        }
                        g.insert(
                            artifact_path.to_path_buf(),
                            (window, post_ast, post_sst, actual_h),
                        );
                    }
                }
            }
        }
    }
    Ok(actual_h)
}

struct PreverifiedExportLocal { tv: serde_json::Value, arts: (u64, u64, u64) }
struct PreverifiedExportCtx { ext_map: HashMap<String, PathBuf>, locals: HashMap<(PathBuf, bool, Option<PathBuf>, bool), PreverifiedExportLocal> }

fn resolve_export_module_paths(cfg: &ProjectConfig, dag: &ModuleDag, requester: &ModuleNode, mod_name: &str, ext_map: Option<&HashMap<String, PathBuf>>) -> Option<(Option<PathBuf>, PathBuf, Option<PathBuf>, bool)> {
    if let Some(n) = dag.nodes.get(mod_name) { return Some((Some(n.src_path.clone()), n.olean_path.clone(), Some(n.c_path.clone()), true)); }
    let external = match ext_map { Some(em) => em.get(mod_name), None => requester.external_olean_deps.iter().find(|(m, _)| m == mod_name).map(|(_, p)| p).or_else(|| dag.nodes.values().flat_map(|n| n.external_olean_deps.iter()).find(|(m, _)| m == mod_name).map(|(_, p)| p)) };
    if let Some(sp) = resolve_importable_module_in_package(&cfg.root_pkg, true, mod_name).or_else(|| cfg.dep_pkgs.iter().find_map(|dp| resolve_importable_module_in_package(dp, false, mod_name))) {
        let expected = spec_olean_path(&sp); let c = external.is_none_or(|p| p == &expected).then(|| sp.build_ir_dir.join(format!("{}.c", module_name_to_rel_slash(mod_name))));
        Some((Some(sp.src_path), external.cloned().unwrap_or(expected), c, false))
    } else if let Some(p) = external { Some((None, p.clone(), None, false)) } else if let ImportSite::Prebuilt(p) = resolve_import_site(cfg, mod_name) { Some((None, p, None, false)) } else { None }
}

fn build_preverified_export_ctx(cfg: &ProjectConfig, dag: &ModuleDag, requester: &ModuleNode, seed_imports: &[ParsedImport], memo: &HashMap<(String, bool), LakeModuleExportInfo>, allow_stale_src_in_dag: bool) -> PreverifiedExportCtx {
    let mut ext_map: HashMap<String, PathBuf> = HashMap::new();
    for n in dag.nodes.values() { for (m, p) in &n.external_olean_deps { ext_map.entry(m.clone()).or_insert_with(|| p.clone()); } }
    for (m, p) in requester.external_olean_deps.iter().rev() { ext_map.insert(m.clone(), p.clone()); }
    let ((memo_flag, allow_missing), mut seen) = ((requester.needs_c && !allow_stale_src_in_dag, allow_stale_src_in_dag || !requester.needs_c), HashSet::new());
    let (mut frontier, mut work_set, mut work_items) = (seed_imports.iter().map(|i| i.module.clone()).filter(|m| seen.insert(m.clone())).collect::<Vec<_>>(), HashSet::new(), Vec::new());
    while !frontier.is_empty() {
        let mut next_frontier = Vec::new();
        for mod_name in frontier {
            if memo.contains_key(&(mod_name.clone(), memo_flag)) || (!memo_flag && memo.contains_key(&(mod_name.clone(), true))) { continue; }
            let Some((src_opt, olean_path, c_path, _)) = resolve_export_module_paths(cfg, dag, requester, &mod_name, Some(&ext_map)) else { continue; };
            let hdr_opt = src_opt.as_ref().filter(|p| p.is_file()).and_then(|sp| load_source_analysis_cached(sp).ok().map(|an| an.header.clone()).or_else(|| crate::lake_build::read_source_text_blake3_and_header_cached(sp).map(|(_, _, h)| h)));
            let is_mod = hdr_opt.as_ref().map(|h| h.is_module).unwrap_or_else(|| PathBuf::from(format!("{}.server", olean_path.display())).is_file());
            let key = (olean_path, is_mod, c_path, allow_missing); if work_set.insert(key.clone()) { work_items.push(key); }
            if let Some(hdr) = hdr_opt { for sub in hdr.import_specs { if seen.insert(sub.module.clone()) { next_frontier.push(sub.module); } } }
        }
        frontier = next_frontier;
    }
    let mut locals = HashMap::new();
    if work_items.len() >= 4 {
        let (workers, next_idx, shm_scope, items_ref) = (std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4).clamp(1, 16).min(work_items.len()), std::sync::atomic::AtomicUsize::new(0), crate::shm_cache::ThreadShmScope::capture(), work_items.as_slice());
        let pairs: Vec<_> = std::thread::scope(|s| {
            let handles: Vec<_> = (0..workers).map(|_| {
                let (idx_ref, shm) = (&next_idx, shm_scope.clone());
                s.spawn(move || {
                    let (_shm, mut out) = (shm.enter(), Vec::new());
                    loop {
                        let i = idx_ref.fetch_add(1, Ordering::Relaxed); if i >= items_ref.len() { break; }
                        let (ref op, is_mod, ref cp, allow_miss) = items_ref[i];
                        let tv_res = if let Some(ref c) = cp { verify_trace_outputs_against_artifacts_ext(op, is_mod, Some((c.as_path(), false)), allow_miss) } else { verify_trace_outputs_against_artifacts_with_existing_c_ext(op, is_mod, allow_miss) };
                        if let (Ok(tv), Ok(arts)) = (tv_res, compute_module_arts_traces(op, is_mod, true)) { out.push((items_ref[i].clone(), PreverifiedExportLocal { tv, arts })); }
                    }
                    out
                })
            }).collect();
            handles.into_iter().flat_map(|h| h.join().unwrap_or_default()).collect()
        });
        locals.extend(pairs);
    }
    PreverifiedExportCtx { ext_map, locals }
}

pub(crate) fn verify_external_deps_hygiene_and_digests(cfg: &ProjectConfig, canon_dir: &Path, unique_ext_paths: &[(String, PathBuf)], allowed_axioms: &[String], preserve_project: bool, max_jobs: usize, olean_digests: &mut HashMap<String, String>, tier_digests: &mut HashMap<String, ModuleArtifactTierDigests>) -> Result<HashSet<String>> {
    let (pre_pkg_dirs, mut ext_needs_audit) = (super::host_effects::PreCanonPkgDirs::new(cfg), HashSet::new());
    if unique_ext_paths.len() >= 2 && max_jobs > 1 {
        let (workers, next_idx, shm_scope) = (max_jobs.min(8).min(unique_ext_paths.len()), std::sync::atomic::AtomicUsize::new(0), crate::shm_cache::ThreadShmScope::capture());
        let mut computed: Vec<(usize, String, Result<bool>, Option<Result<ModuleArtifactTierDigests>>)> = std::thread::scope(|s| {
            let handles: Vec<_> = (0..workers).map(|_| {
                let (idx_ref, dirs_r, shm) = (&next_idx, &pre_pkg_dirs, shm_scope.clone());
                s.spawn(move || {
                    let (_shm, mut local) = (shm.enter(), Vec::new());
                    loop {
                        let i = idx_ref.fetch_add(1, Ordering::Relaxed); if i >= unique_ext_paths.len() { break; }
                        let (ref m, ref p) = unique_ext_paths[i];
                        let h = super::host_effects::verify_imported_package_module_source_hygiene_with_dirs(cfg, m, p, allowed_axioms, Some(dirs_r));
                        let td = h.is_ok().then(|| compute_module_artifact_tier_digests_parallel_safe(p, preserve_project || !p.starts_with(canon_dir)));
                        local.push((i, m.clone(), h, td));
                    }
                    local
                })
            }).collect();
            handles.into_iter().flat_map(|h| h.join().unwrap_or_else(|_| vec![(0, String::new(), Err(anyhow::anyhow!("External `.olean` digest worker panicked")), None)])).collect()
        });
        computed.sort_by_key(|(i, _, _, _)| *i); let mut td_items = Vec::with_capacity(computed.len());
        for (_, m, h, td) in computed { if h? { ext_needs_audit.insert(m.clone()); } td_items.push((m, td.unwrap())); }
        for (m, td_res) in td_items { let td = td_res?; olean_digests.insert(m.clone(), td.full.clone()); tier_digests.insert(m, td); }
    } else {
        for (m, p) in unique_ext_paths { if super::host_effects::verify_imported_package_module_source_hygiene_with_dirs(cfg, m, p, allowed_axioms, Some(&pre_pkg_dirs))? { ext_needs_audit.insert(m.clone()); } }
        for (m, p) in unique_ext_paths { let td = compute_module_artifact_tier_digests_with_policy(p, preserve_project || !p.starts_with(canon_dir))?; olean_digests.insert(m.clone(), td.full.clone()); tier_digests.insert(m.clone(), td); }
    }
    Ok(ext_needs_audit)
}

pub(crate) fn compute_lake_export_info(
    cfg: &ProjectConfig,
    dag: &ModuleDag,
    requester: &ModuleNode,
    mod_name: &str,
    memo: &mut HashMap<(String, bool), LakeModuleExportInfo>,
    visiting: &mut HashSet<String>,
) -> Result<LakeModuleExportInfo> {
    compute_lake_export_info_opts_ext(cfg, dag, requester, mod_name, memo, visiting, false, None)
}

pub(super) fn compute_lake_export_info_opts(
    cfg: &ProjectConfig,
    dag: &ModuleDag,
    requester: &ModuleNode,
    mod_name: &str,
    memo: &mut HashMap<(String, bool), LakeModuleExportInfo>,
    visiting: &mut HashSet<String>,
    allow_stale_src_in_dag: bool,
) -> Result<LakeModuleExportInfo> {
    compute_lake_export_info_opts_ext(cfg, dag, requester, mod_name, memo, visiting, allow_stale_src_in_dag, None)
}

#[allow(clippy::too_many_arguments)]
fn compute_lake_export_info_opts_ext(
    cfg: &ProjectConfig,
    dag: &ModuleDag,
    requester: &ModuleNode,
    mod_name: &str,
    memo: &mut HashMap<(String, bool), LakeModuleExportInfo>,
    visiting: &mut HashSet<String>,
    allow_stale_src_in_dag: bool,
    pre_ctx: Option<&PreverifiedExportCtx>,
) -> Result<LakeModuleExportInfo> {
    let memo_key = (
        mod_name.to_string(),
        requester.needs_c && !allow_stale_src_in_dag,
    );
    if let Some(info) = memo.get(&memo_key).or_else(|| {
        (!memo_key.1)
            .then(|| memo.get(&(mod_name.to_string(), true)))
            .flatten()
    }) {
        return Ok(*info);
    }
    if !visiting.insert(mod_name.to_string()) {
        anyhow::bail!(
            "Import cycle detected while computing Lake export trace for `{}`",
            mod_name
        );
    }
    let Some((src_opt, olean_path, c_path, is_in_dag)) =
        resolve_export_module_paths(cfg, dag, requester, mod_name, pre_ctx.map(|c| &c.ext_map))
    else {
        visiting.remove(mod_name);
        anyhow::bail!("Unresolved workspace/package import `{}`", mod_name);
    };
    let srv_path = PathBuf::from(format!("{}.server", olean_path.display()));
    let dep_src_info = match src_opt {
        Some(ref sp) if sp.is_file() => {
            let (src_lake_h, hdr) = if let Ok(an) = load_source_analysis_cached(sp) {
                (an.lake_text_hash, an.header.clone())
            } else if let Some((s, _, h)) =
                crate::lake_build::read_source_text_blake3_and_header_cached(sp)
            {
                (lake_hash_text(s.as_ref()), h)
            } else {
                let s = fs::read_to_string(sp)?;
                let h = parse_header_info(&s);
                (lake_hash_text(&s), h)
            };
            if let Some(ref herr) = hdr.header_error {
                anyhow::bail!(
                    "Invalid module header in dependency `{}` ({}): {}",
                    mod_name,
                    sp.display(),
                    herr
                );
            }
            Some((sp.clone(), src_lake_h, hdr))
        }
        _ => None,
    };
    let is_mod = dep_src_info
        .as_ref()
        .map(|(_, _, h)| h.is_module)
        .unwrap_or_else(|| srv_path.is_file());
    let allow_missing = allow_stale_src_in_dag || !requester.needs_c;
    let pre_local = pre_ctx.and_then(|ctx| ctx.locals.get(&(olean_path.clone(), is_mod, c_path.clone(), allow_missing)));
    let (tv, (arts_trace, meta_arts_trace, all_arts_trace)) = if let Some(loc) = pre_local {
        (loc.tv.clone(), loc.arts)
    } else {
        let tv = if let Some(c) = c_path { verify_trace_outputs_against_artifacts_ext(&olean_path, is_mod, Some((&c, false)), allow_missing) }
            else { verify_trace_outputs_against_artifacts_with_existing_c_ext(&olean_path, is_mod, allow_missing) }?;
        (tv, compute_module_arts_traces(&olean_path, is_mod, true)?)
    };
    if !is_in_dag && dep_src_info.is_some() && lake_trace_is_synthetic(&tv) {
        visiting.remove(mod_name);
        anyhow::bail!(
            "Dependency trace `{}` was restored from Lake's artifact cache; its `depHash` is not recomputed outside the module DAG",
            olean_path.with_extension("trace").display()
        );
    }
    if !(allow_stale_src_in_dag && is_in_dag) {
        if let Some((_, src_lake_h, _)) = dep_src_info {
            if lake_trace_inputs(&tv).is_some() {
                let expected_src_h = format!("{:016x}", src_lake_h);
                let src_matched = trace_recorded_src_hash(&tv) == Some(expected_src_h.as_str())
                    || tv
                        .pointer("/inputs/3/1")
                        .and_then(|v| v.as_str())
                        .is_some_and(|s| s == expected_src_h)
                    || tv
                        .pointer("/inputs/4/1")
                        .and_then(|v| v.as_str())
                        .is_some_and(|s| s == expected_src_h);
                if !src_matched {
                    anyhow::bail!(
                        "Dependency trace `{}` recorded source hash does not match `{}`",
                        olean_path.with_extension("trace").display(),
                        mod_name
                    );
                }
            }
        }
    }
    let mut trans_trace = LAKE_NIL_HASH;
    let mut meta_trans_trace = LAKE_NIL_HASH;
    let mut all_trans_trace = LAKE_NIL_HASH;
    let mut legacy_trans_trace = LAKE_NIL_HASH;
    if let Some((_, _, ref dh)) = dep_src_info {
        let mut import_entries = Vec::new();
        for sub_imp in &dh.import_specs {
            let in_ext = match pre_ctx {
                Some(ctx) => ctx.ext_map.contains_key(&sub_imp.module),
                None => requester.external_olean_deps.iter().any(|(m, _)| m == &sub_imp.module)
                    || dag.nodes.values().any(|n| n.external_olean_deps.iter().any(|(m, _)| m == &sub_imp.module)),
            };
            let is_ws_or_pkg = dag.nodes.contains_key(&sub_imp.module)
                || in_ext
                || resolve_importable_module_in_package(&cfg.root_pkg, true, &sub_imp.module)
                    .is_some()
                || cfg.dep_pkgs.iter().any(|dp| {
                    resolve_importable_module_in_package(dp, false, &sub_imp.module).is_some()
                })
                || matches!(
                    resolve_import_site(cfg, &sub_imp.module),
                    ImportSite::Module(_) | ImportSite::Prebuilt(_)
                );
            if !is_ws_or_pkg
                && is_builtin_toolchain_module(
                    &cfg.toolchain_lib_lean,
                    Some(&cfg.lean_githash),
                    &sub_imp.module,
                )
            {
                continue;
            }
            let sub_exp = compute_lake_export_info_opts_ext(
                cfg,
                dag,
                requester,
                &sub_imp.module,
                memo,
                visiting,
                allow_stale_src_in_dag,
                pre_ctx,
            )?;
            if !is_in_dag {
                import_entries.extend(lake_import_trace_entries(is_mod, sub_imp, &sub_exp));
            }
            fold_lake_export_traces(
                &mut trans_trace,
                &mut meta_trans_trace,
                &mut all_trans_trace,
                &mut legacy_trans_trace,
                sub_imp,
                &sub_exp,
            );
        }
        if !is_in_dag && lake_trace_inputs(&tv).is_some() {
            if let Some(actual_imports_h) = recorded_trace_imports_hash(&tv) {
                let expected_imports_h = if import_entries.is_empty() {
                    LAKE_NIL_HASH
                } else {
                    lake_input_hash(&serde_json::Value::Array(import_entries))?
                };
                if actual_imports_h != expected_imports_h {
                    visiting.remove(mod_name);
                    anyhow::bail!(
                        "Dependency trace `{}` recorded import hash does not match current imports of `{}`",
                        olean_path.with_extension("trace").display(),
                        mod_name
                    );
                }
            }
        }
    } else {
        let pb_info = with_shared_lake_closure_cache(
            cfg,
            false,
            !crate::lake_build::worktree_auto_link_disabled(&cfg.root_pkg.pkg_root),
            |pb_cache| prebuilt_olean_export_info(cfg, false, &olean_path, pb_cache),
        )
        .ok_or_else(|| {
            anyhow::anyhow!(
                "Source-less dependency `{}` at {} failed transitive prebuilt trace verification",
                mod_name,
                olean_path.display()
            )
        })?;
        visiting.remove(mod_name);
        memo.insert(memo_key, pb_info);
        return Ok(pb_info);
    }
    visiting.remove(mod_name);
    let info = LakeModuleExportInfo {
        arts_trace,
        meta_arts_trace,
        all_arts_trace,
        trans_trace,
        meta_trans_trace,
        all_trans_trace,
        legacy_trans_trace,
    };
    memo.insert(memo_key, info);
    Ok(info)
}

#[inline]
pub(super) fn nonzero_u64_digest(raw: u64) -> u64 {
    if raw == 0 {
        1
    } else {
        raw
    }
}

pub(super) fn nonzero_blake3_u64(s: &str) -> u64 {
    if s.is_empty() {
        return 0;
    }
    let bytes = blake3::hash(s.as_bytes());
    let mut arr = [0u8; 8];
    arr.copy_from_slice(&bytes.as_bytes()[..8]);
    nonzero_u64_digest(u64::from_le_bytes(arr))
}

pub(super) fn relativize_diagnostic_file_path(
    cfg: &ProjectConfig,
    node: &ModuleNode,
    raw_file: &str,
) -> String {
    let p = Path::new(raw_file);
    if p.is_absolute() {
        for base in [&node.pkg_root, &cfg.root_pkg.pkg_root] {
            if let Ok(rel) = p.strip_prefix(base) {
                let s = rel.to_string_lossy().replace('\\', "/");
                if !s.is_empty() {
                    return s;
                }
            }
        }
    }
    raw_file.replace('\\', "/")
}

pub(super) fn parse_lean_diagnostic_header<'a>(
    cfg: &ProjectConfig,
    node: &ModuleNode,
    line: &'a str,
) -> Option<(&'static str, String, &'a str)> {
    for (needle, level) in [
        (": warning: ", "warning"),
        (": info: ", "info"),
        (": error: ", "error"),
    ] {
        let Some((lhs, msg_rest)) = line.split_once(needle) else {
            continue;
        };
        let Some((before_col, col_str)) = lhs.rsplit_once(':') else {
            continue;
        };
        let Some((file_part, line_str)) = before_col.rsplit_once(':') else {
            continue;
        };
        if !line_str.is_empty()
            && line_str.bytes().all(|b| b.is_ascii_digit())
            && !col_str.is_empty()
            && col_str.bytes().all(|b| b.is_ascii_digit())
            && !file_part.is_empty()
        {
            let rel_file = relativize_diagnostic_file_path(cfg, node, file_part);
            return Some((level, format!("{rel_file}:{line_str}:{col_str}"), msg_rest));
        }
    }
    None
}

/// A `lean --json` message line as a Lake `.trace` log entry: `<file>:<line>:<col>: <data>` (or
/// just `<data>` without a position) at its severity, as Lake logs it.
fn lean_json_message_entry(
    cfg: &ProjectConfig,
    node: &ModuleNode,
    line: &str,
) -> Option<serde_json::Value> {
    if !line.starts_with('{') {
        return None;
    }
    let msg: serde_json::Value = serde_json::from_str(line).ok()?;
    let level = match msg.get("severity")?.as_str()? {
        "information" => "info",
        "warning" => "warning",
        "error" => "error",
        _ => return None,
    };
    let data = msg.get("data")?.as_str()?.trim_end();
    let pos = msg.get("pos").and_then(|p| {
        Some((p.get("line")?.as_u64()?, p.get("column")?.as_u64()?))
    });
    let file = msg.get("fileName").and_then(|f| f.as_str());
    let message = match (file, pos) {
        (Some(file), Some((l, c))) => format!(
            "{}:{l}:{c}: {data}",
            relativize_diagnostic_file_path(cfg, node, file)
        ),
        _ => data.to_string(),
    };
    Some(serde_json::json!({ "level": level, "message": message }))
}

/// A trace log in `lean`'s own text form (`<file>:<line>:<col>: <severity>: <text>`), for
/// errors shown to people and to tools that read Lean's output.
pub(super) fn format_trace_log_like_lean(trace_log: &[serde_json::Value]) -> String {
    let mut out = String::new();
    for entry in trace_log {
        let (Some(lvl), Some(msg)) = (
            entry.get("level").and_then(|v| v.as_str()),
            entry.get("message").and_then(|v| v.as_str()),
        ) else {
            continue;
        };
        let line = match (lvl, split_diagnostic_position(msg)) {
            ("info", None) => msg.to_string(),
            ("info", Some((f, l, c, t))) => format!("{f}:{l}:{c}: {t}"),
            (_, Some((f, l, c, t))) => format!("{f}:{l}:{c}: {lvl}: {t}"),
            (_, None) => format!("{lvl}: {msg}"),
        };
        out.push_str(line.trim_end());
        out.push('\n');
    }
    out
}

/// Splits a Lean compile's stdout (`lean --json`) into Lake `.trace` log entries, one per
/// message. Other output keeps the text form: a diagnostic header starts an entry with its
/// continuation lines, and anything else (e.g. `IO.println` at elaboration) starts an `info`
/// entry, or an `error` / `warning` one when it says so. The log is the module's only record of
/// its messages: it is cached with the module and printed and reported from there whichever
/// path settles the module.
pub(super) fn parse_lean_diagnostics_for_lake(
    cfg: &ProjectConfig,
    node: &ModuleNode,
    raw_stdout: &str,
) -> Vec<serde_json::Value> {
    let mut trace_log: Vec<serde_json::Value> = Vec::new();
    let mut cur_entry: Option<(&'static str, String)> = None;
    let flush = |cur: &mut Option<(&'static str, String)>, log_out: &mut Vec<serde_json::Value>| {
        if let Some((lvl, msg)) = cur.take() {
            log_out.push(serde_json::json!({
                "level": lvl,
                "message": msg.trim_end(),
            }));
        }
    };
    for raw_line in raw_stdout.lines() {
        let line = raw_line.strip_suffix('\r').unwrap_or(raw_line);
        if let Some(entry) = lean_json_message_entry(cfg, node, line) {
            flush(&mut cur_entry, &mut trace_log);
            trace_log.push(entry);
        } else if let Some((lvl, loc, msg_rest)) = parse_lean_diagnostic_header(cfg, node, line) {
            flush(&mut cur_entry, &mut trace_log);
            cur_entry = Some((lvl, format!("{loc}: {msg_rest}")));
        } else if let Some((_, ref mut acc)) = cur_entry {
            acc.push('\n');
            acc.push_str(line);
        } else if !line.trim().is_empty() {
            let (lvl, msg) = [("error", "error: "), ("warning", "warning: ")]
                .into_iter()
                .find_map(|(lvl, prefix)| line.strip_prefix(prefix).map(|m| (lvl, m)))
                .unwrap_or(("info", line));
            cur_entry = Some((lvl, msg.to_string()));
        }
    }
    flush(&mut cur_entry, &mut trace_log);
    trace_log
}

/// Prints a module's stored log as Lake does. Compiled, CAS-restored and reused modules print
/// the same log, so a cached build prints what a fresh one did.
pub(crate) fn print_lake_trace_log(trace_log: &[serde_json::Value]) {
    print!("{}", format_lake_trace_log_stdout(trace_log));
}

pub(crate) fn format_lake_trace_log_stdout(trace_log: &[serde_json::Value]) -> String {
    let mut out = String::new();
    for entry in trace_log {
        let Some(lvl) = entry.get("level").and_then(|v| v.as_str()) else {
            continue;
        };
        if lvl == "trace" {
            continue;
        }
        let Some(msg) = entry.get("message").and_then(|v| v.as_str()) else {
            continue;
        };
        out.push_str(lvl);
        out.push_str(": ");
        out.push_str(msg.trim_end());
        out.push('\n');
    }
    out
}

/// Splits a trace log message `<file>:<line>:<col>: <text>` into its position and text.
fn split_diagnostic_position(message: &str) -> Option<(&str, u64, u64, &str)> {
    let head = message.split('\n').next().unwrap_or("");
    for (i, _) in head.match_indices(':') {
        let Some((line_s, rest)) = head[i + 1..].split_once(':') else {
            break;
        };
        let Some((col_s, text)) = rest
            .split_once(": ")
            .or_else(|| rest.strip_suffix(':').map(|c| (c, &rest[rest.len()..])))
        else {
            continue;
        };
        if let (Ok(line), Ok(col)) = (line_s.parse::<u64>(), col_s.parse::<u64>()) {
            let text_start = text.as_ptr() as usize - message.as_ptr() as usize;
            return Some((&message[..i], line, col, &message[text_start..]));
        }
    }
    None
}

/// One JSON-lines record per message of `trace_log`: module, origin, severity, file, line,
/// column, message. Messages without a position (plain output) have `null` file, line and
/// column.
pub(crate) fn module_diagnostic_records(
    module: &str,
    origin: Option<&str>,
    trace_log: &[serde_json::Value],
) -> Vec<serde_json::Value> {
    trace_log
        .iter()
        .filter_map(|entry| {
            let severity = entry.get("level")?.as_str()?;
            if severity == "trace" {
                return None;
            }
            let message = entry.get("message")?.as_str()?;
            let (file, line, column, text) = match split_diagnostic_position(message) {
                Some((f, l, c, t)) => (Some(f), Some(l), Some(c), t),
                None => (None, None, None, message),
            };
            Some(serde_json::json!({
                "module": module,
                "origin": origin,
                "severity": severity,
                "file": file,
                "line": line,
                "column": column,
                "message": text,
            }))
        })
        .collect()
}

/// The diagnostics report of a successful build of `targets`: the stored Lean messages of every
/// root-package module in their cone, in module order, read from the Lake `.trace` logs the build
/// left. Every path that settles a module (compile, CAS restore, up-to-date reuse, a
/// `module_full` hit) leaves that log, so the report does not depend on which path ran. `origin`
/// is `compiled` / `cached` / `reused` when the native module builder settled the cone
/// (`native`), and `null` otherwise.
pub fn build_diagnostics_report(
    project_dir: &Path,
    targets: &[String],
    is_untrusted: bool,
    native: Option<&NativeBuildReport>,
) -> Result<Vec<serde_json::Value>> {
    // With worktree linking disabled the build leaves the checkout's `.lake` alone, so a compiled
    // module's messages never reach its `.trace` and the report would show an older log.
    anyhow::ensure!(
        !crate::lake_build::worktree_auto_link_disabled(project_dir),
        "`--diagnostics-out` reads the module `.trace` logs, which a build with worktree \
         linking disabled does not write"
    );
    // The root modules of the cone the native builder settled, or else of the cone the targets
    // name (`X:exe` names the same cone as `X`).
    let mut nodes: Vec<(String, PathBuf)> = match native {
        Some(rep) => rep.root_modules.clone(),
        None => {
            let cfg = resolve_project_config_with_trust(project_dir, is_untrusted)?;
            let targets: Vec<String> = targets
                .iter()
                .map(|t| t.strip_suffix(":exe").unwrap_or(t).to_string())
                .collect();
            let dag = build_module_dag_with_trust(&cfg, &targets, is_untrusted)?;
            dag.nodes
                .values()
                .filter(|n| n.is_root_pkg)
                .map(|n| (n.module_name.clone(), n.olean_path.clone()))
                .collect()
        }
    };
    nodes.sort();
    let compiled: HashSet<&str> = native
        .map(|rep| rep.compiled_modules.iter().map(String::as_str).collect())
        .unwrap_or_default();
    let cached: HashSet<&str> = native
        .map(|rep| rep.cached_modules.iter().map(String::as_str).collect())
        .unwrap_or_default();
    let origin_of = |module: &str| {
        native.map(|_| {
            if compiled.contains(module) {
                "compiled"
            } else if cached.contains(module) {
                "cached"
            } else {
                "reused"
            }
        })
    };
    Ok(nodes
        .into_iter()
        .flat_map(|(module, olean)| {
            module_diagnostic_records(
                &module,
                origin_of(&module),
                &read_trace_log_at(&olean.with_extension("trace")),
            )
        })
        .collect())
}

pub(super) fn read_existing_trace_log(node: &ModuleNode) -> Vec<serde_json::Value> {
    read_trace_log_at(&node.olean_path.with_extension("trace"))
}

fn read_trace_log_at(trace_path: &Path) -> Vec<serde_json::Value> {
    let Ok(bytes) = fs::read(trace_path) else {
        return Vec::new();
    };
    let Ok(val) = serde_json::from_slice::<serde_json::Value>(&bytes) else {
        return Vec::new();
    };
    val.get("log")
        .and_then(|v| v.as_array())
        .cloned()
        .unwrap_or_default()
}

pub fn write_lake_module_hashes_and_trace(
    cfg: &ProjectConfig,
    dag: &ModuleDag,
    node: &ModuleNode,
    expected_artifact_digest: &str,
    audited_artifact_digest: Option<&str>,
    kernel_audit_clean: bool,
) -> Result<()> {
    let mut exp_memo: HashMap<(String, bool), LakeModuleExportInfo> = HashMap::new();
    write_lake_module_hashes_and_trace_with_memo(
        cfg,
        dag,
        node,
        expected_artifact_digest,
        audited_artifact_digest,
        kernel_audit_clean,
        &[],
        &mut exp_memo,
    )
}

#[allow(clippy::too_many_arguments)]
/// A `[hygiene] test_modules` module that is, or imports, a module whose `run_cmd` was waived:
/// tainted, never cached, and given no Lake sidecars.
pub(super) fn waived_test_closure(dag: &ModuleDag, node: &ModuleNode) -> bool {
    if crate::splitter::hygiene_negative_control_module(&node.module_name) {
        return true;
    }
    if !crate::splitter::hygiene_test_module(&node.module_name) {
        return false;
    }
    let mut stack = vec![node.module_name.clone()];
    let mut seen = HashSet::new();
    while let Some(m) = stack.pop() {
        if !seen.insert(m.clone()) {
            continue;
        }
        if crate::splitter::hygiene_negative_control_module(&m) {
            return true;
        }
        let Some(n) = dag.nodes.get(&m) else {
            continue;
        };
        if load_source_analysis_cached(&n.src_path)
            .is_ok_and(|an| an.hygiene.waived_as_test_module(&m))
        {
            return true;
        }
        stack.extend(n.direct_dag_deps.iter().cloned());
    }
    false
}

pub(super) fn write_lake_module_hashes_and_trace_with_memo(
    cfg: &ProjectConfig,
    dag: &ModuleDag,
    node: &ModuleNode,
    expected_artifact_digest: &str,
    audited_artifact_digest: Option<&str>,
    kernel_audit_clean: bool,
    trace_log: &[serde_json::Value],
    exp_memo: &mut HashMap<(String, bool), LakeModuleExportInfo>,
) -> Result<()> {
    // Lake sidecars would let Lake reuse an artifact the publication gate never admitted; a
    // waived test closure is rebuilt by turbo-lean every time instead.
    if waived_test_closure(dag, node) {
        let _ = fs::remove_file(node.olean_path.with_extension("trace"));
        for p in [&node.olean_path, &node.ilean_path, &node.c_path] {
            let _ = fs::remove_file(format!("{}.hash", p.display()));
        }
        return Ok(());
    }
    let lock = PUBLISH_LOCK.get_or_init(|| Mutex::new(()));
    let _guard = lock
        .lock()
        .map_err(|_| anyhow::anyhow!("Module artifact publication mutex poisoned"))?;
    let _flock_guard = acquire_publish_flock(&node.pkg_root, false)?;
    write_lake_module_hashes_and_trace_lockless(
        cfg,
        dag,
        node,
        expected_artifact_digest,
        audited_artifact_digest,
        kernel_audit_clean,
        trace_log,
        exp_memo,
        &_flock_guard,
    )
}

/// W2-PARALLEL-RESTORE: [`write_lake_module_hashes_and_trace_with_memo`] with the in-process
/// `PUBLISH_LOCK` and per-package flock already held by the caller (once per wave, not once per
/// module). Per-module sidecar files are disjoint, so a parallel wave of these calls is exactly
/// the serial behavior; cross-publisher safety still comes from the shared flock.
#[allow(clippy::too_many_arguments)]
pub(super) fn write_lake_module_hashes_and_trace_lockless(
    cfg: &ProjectConfig,
    dag: &ModuleDag,
    node: &ModuleNode,
    expected_artifact_digest: &str,
    audited_artifact_digest: Option<&str>,
    kernel_audit_clean: bool,
    trace_log: &[serde_json::Value],
    exp_memo: &mut HashMap<(String, bool), LakeModuleExportInfo>,
    _flock_guard: &crate::shm_cache::PublishFlockGuard,
) -> Result<()> {
    let srv_path = PathBuf::from(format!("{}.server", node.olean_path.display()));
    let priv_path = PathBuf::from(format!("{}.private", node.olean_path.display()));
    let ir_path = node.olean_path.with_extension("ir");
    let ir_sig_path = PathBuf::from(format!("{}.sig", ir_path.display()));
    let (src_blake3_matches, hygiene, header, src_h) =
        if let Ok(an) = load_source_analysis_cached(&node.src_path) {
            (
                blake3::Hash::from(an.blake3).to_hex().as_str() == node.src_blake3,
                an.hygiene.clone(),
                an.header.clone(),
                an.lake_text_hash,
            )
        } else {
            let (src_raw_arc, src_b3_opt, cached_hdr_opt, src_read_ok) =
                match crate::lake_build::read_source_text_blake3_and_header_cached(&node.src_path) {
                    Some((s, b3, h)) => (s, Some(b3), Some(h), true),
                    None => match fs::read_to_string(&node.src_path) {
                        Ok(s) => (std::sync::Arc::from(s), None, None, true),
                        Err(_) => (std::sync::Arc::from(""), None, None, false),
                    },
                };
            let src_raw: &str = src_raw_arc.as_ref();
            let b3_ok = src_read_ok
                && match src_b3_opt.as_deref() {
                    Some(b3) => b3 == node.src_blake3,
                    None => blake3::hash(src_raw.as_bytes()).to_hex().as_str() == node.src_blake3,
                };
            let hyg = if src_read_ok {
                load_source_hygiene_cached(&node.src_path).unwrap_or_else(|_| {
                    splitter::audit_hygiene(&splitter::strip_lean_comments(src_raw))
                })
            } else {
                splitter::HygieneReport::default()
            };
            let hdr = cached_hdr_opt.unwrap_or_else(|| parse_header_info(src_raw));
            let sh = lake_hash_text(src_raw);
            (b3_ok, hyg, hdr, sh)
        };
    let sorry_ok = !node.is_root_pkg || !hygiene.has_sorry;
    let axiom_ok = !hygiene.has_axiom
        || !node.is_root_pkg
        || splitter::HygieneReport::has_custom_axiom_policy();
    let checking_weakening_ok = if node_is_git_pinned_manifest_package(cfg, node) {
        !hygiene.has_checking_weakening_option
    } else {
        !hygiene.checking_weakening_for_module(&node.module_name)
    };
    let no_forbidden_proof_tokens = sorry_ok
        && axiom_ok
        && (!node.is_root_pkg || !hygiene.native_violation())
        && (!node.is_root_pkg || !hygiene.has_trust_compiler)
        && checking_weakening_ok;
    let skeleton_clean = src_blake3_matches && no_forbidden_proof_tokens;
    let is_stubbed_skeleton = !sorry_ok || !no_forbidden_proof_tokens || !src_blake3_matches;
    let olean_h_res = verify_and_hash_artifact_bytes(&node.olean_path, false, false);
    let ilean_h_res = verify_and_hash_artifact_bytes(&node.ilean_path, false, false);
    let c_h_res = if is_regular_nonempty_file(&node.c_path) {
        Some(verify_and_hash_artifact_bytes(&node.c_path, false, false))
    } else if node.needs_c {
        Some(Err(anyhow::anyhow!("Required .c artifact missing")))
    } else {
        None
    };
    let mod_companions_res = if node.is_module {
        Some((
            verify_and_hash_artifact_bytes(&srv_path, false, false),
            verify_and_hash_artifact_bytes(&priv_path, false, false),
            module_ir_sig_hash(&node.olean_path, false),
            verify_and_hash_artifact_bytes(&ir_path, false, false),
        ))
    } else {
        None
    };
    let actual_art_digest_opt =
        compute_olean_artifact_set_digest_locked(&node.olean_path, Some(&_flock_guard)).ok();
    let digest_matches = !expected_artifact_digest.is_empty()
        && actual_art_digest_opt.as_deref() == Some(expected_artifact_digest);
    let all_shards_certified =
        validate_materialized_module_artifacts(node, false) && sorry_ok && digest_matches;
    let artifact_hashes_match = digest_matches
        && olean_h_res.is_ok()
        && ilean_h_res.is_ok()
        && c_h_res.as_ref().is_none_or(|r| r.is_ok())
        && mod_companions_res
            .as_ref()
            .is_none_or(|(s, p, rs, r)| s.is_ok() && p.is_ok() && rs.is_ok() && r.is_ok());
    let mut import_entries = Vec::new();
    let mut dep_trace_fresh = header.header_error.is_none() && header.is_module == node.is_module;
    let mut visiting = HashSet::new();
    if dep_trace_fresh {
        let pre_ctx = build_preverified_export_ctx(cfg, dag, node, &header.import_specs, exp_memo, false);
        for imp in &header.import_specs {
            let is_ws_or_pkg = dag.nodes.contains_key(&imp.module)
                || pre_ctx.ext_map.contains_key(&imp.module)
                || resolve_importable_module_in_package(&cfg.root_pkg, true, &imp.module).is_some()
                || cfg.dep_pkgs.iter().any(|dp| {
                    resolve_importable_module_in_package(dp, false, &imp.module).is_some()
                })
                || matches!(
                    resolve_import_site(cfg, &imp.module),
                    ImportSite::Module(_) | ImportSite::Prebuilt(_)
                );
            if !is_ws_or_pkg {
                if is_builtin_toolchain_module(
                    &cfg.toolchain_lib_lean,
                    Some(&cfg.lean_githash),
                    &imp.module,
                ) {
                    continue;
                }
                dep_trace_fresh = false;
                break;
            }
            match compute_lake_export_info_opts_ext(cfg, dag, node, &imp.module, exp_memo, &mut visiting, false, Some(&pre_ctx)) {
                Ok(exp_info) => {
                    import_entries.extend(lake_import_trace_entries(
                        node.is_module,
                        imp,
                        &exp_info,
                    ));
                }
                Err(_) => {
                    dep_trace_fresh = false;
                    break;
                }
            }
        }
    }
    let raw_imp_dynlibs = if node.platform_independent == Some(true) {
        Vec::new()
    } else {
        compute_module_raw_import_dynlibs(dag, node)
    };
    let inputs_opt = build_expected_lake_module_inputs_value(
        cfg,
        &node.pkg_root,
        &node.pkg_name,
        &node.pkg_base_name,
        &node.target_name,
        node.is_exe_target,
        &node.module_name,
        node.is_module,
        node.platform_independent,
        &node.lean_options,
        &node.strong_args,
        &node.src_path,
        src_h,
        import_entries,
        &raw_imp_dynlibs,
    );
    if inputs_opt.is_none() {
        dep_trace_fresh = false;
    }
    let inputs = inputs_opt.unwrap_or_else(|| serde_json::Value::Array(Vec::new()));
    let dep_hash_opt = lake_input_hash(&inputs).ok();
    let stubbed_placeholder_count = if is_stubbed_skeleton { 1u64 } else { 0u64 };
    let total_shard_count = 1u64;
    let certified_shard_count = if all_shards_certified && artifact_hashes_match {
        1u64
    } else {
        0u64
    };
    let distinct_covered_shard_count = certified_shard_count;
    let expected_interface_digest = nonzero_blake3_u64(&node.src_blake3);
    let actual_interface_digest = if src_blake3_matches {
        expected_interface_digest
    } else {
        0
    };
    let expected_olean_digest = nonzero_blake3_u64(expected_artifact_digest);
    let actual_olean_digest = if artifact_hashes_match {
        actual_art_digest_opt
            .as_deref()
            .map(nonzero_blake3_u64)
            .unwrap_or(0)
    } else {
        0
    };
    let actual_ilean_digest = ilean_h_res
        .as_ref()
        .ok()
        .copied()
        .map(nonzero_u64_digest)
        .unwrap_or(0);
    let expected_ilean_digest = if artifact_hashes_match {
        actual_ilean_digest
    } else {
        0
    };
    let actual_c_digest = match c_h_res {
        Some(Ok(ch)) => nonzero_u64_digest(ch),
        _ => 0,
    };
    let expected_c_digest = if node.needs_c && artifact_hashes_match {
        actual_c_digest
    } else {
        0
    };
    let dep_trace_digest = if dep_trace_fresh {
        dep_hash_opt.map(nonzero_u64_digest).unwrap_or(0)
    } else {
        0
    };
    let audited_digest_u64 = audited_artifact_digest.map(nonzero_blake3_u64).unwrap_or(0);
    if !c_abi::verify_audit_materialize_gate(
        skeleton_clean,
        stubbed_placeholder_count,
        certified_shard_count,
        distinct_covered_shard_count,
        total_shard_count,
        expected_interface_digest,
        actual_interface_digest,
        expected_olean_digest,
        actual_olean_digest,
        expected_ilean_digest,
        actual_ilean_digest,
        node.needs_c,
        expected_c_digest,
        actual_c_digest,
        dep_trace_digest,
        audited_digest_u64,
        kernel_audit_clean,
    ) {
        let ltar_path = node.c_path.with_extension("ltar");
        let bc_path = node.c_path.with_extension("bc");
        for p in [
            &node.olean_path,
            &node.ilean_path,
            &srv_path,
            &priv_path,
            &ir_path,
            &ir_sig_path,
            &node.c_path,
            &ltar_path,
            &bc_path,
        ] {
            let _ = fs::remove_file(format!("{}.hash", p.display()));
        }
        let _ = fs::remove_file(node.olean_path.with_extension("trace"));
        anyhow::bail!(
            "Audit materialization gate `turbo_spec_verify_audit_materialize_gate` rejected sidecar emission for `{}` (skeleton_clean={}, all_shards_certified={}, is_stubbed={}, hashes_match={}, dep_trace_fresh={}, kernel_audit_clean={})",
            node.module_name,
            skeleton_clean,
            all_shards_certified,
            is_stubbed_skeleton,
            artifact_hashes_match,
            dep_trace_fresh,
            kernel_audit_clean
        );
    }
    let dep_hash = dep_hash_opt.ok_or_else(|| {
        anyhow::anyhow!(
            "Failed to compute Lake trace depHash for `{}`",
            node.module_name
        )
    })?;
    let olean_h = olean_h_res?;
    let ilean_h = ilean_h_res?;
    let mut sidecar_writes: Vec<(PathBuf, Vec<u8>)> = vec![
        (
            PathBuf::from(format!("{}.hash", node.olean_path.display())),
            format!("{:016x}", olean_h).into_bytes(),
        ),
        (
            PathBuf::from(format!("{}.hash", node.ilean_path.display())),
            format!("{:016x}", ilean_h).into_bytes(),
        ),
    ];
    let c_h_opt = match c_h_res {
        Some(Ok(ch)) => {
            sidecar_writes.push((
                PathBuf::from(format!("{}.hash", node.c_path.display())),
                format!("{:016x}", ch).into_bytes(),
            ));
            Some(ch)
        }
        _ => {
            let _ = fs::remove_file(format!("{}.hash", node.c_path.display()));
            None
        }
    };
    let mod_companion_hashes =
        if let Some((Ok(srv_h), Ok(priv_h), Ok(ir_sig_h_opt), Ok(ir_h))) = mod_companions_res {
            for (p, h) in [(&srv_path, srv_h), (&priv_path, priv_h), (&ir_path, ir_h)] {
                sidecar_writes.push((
                    PathBuf::from(format!("{}.hash", p.display())),
                    format!("{:016x}", h).into_bytes(),
                ));
            }
            if let Some(ir_sig_h) = ir_sig_h_opt {
                sidecar_writes.push((
                    PathBuf::from(format!("{}.hash", ir_sig_path.display())),
                    format!("{:016x}", ir_sig_h).into_bytes(),
                ));
            } else {
                let _ = fs::remove_file(format!("{}.hash", ir_sig_path.display()));
            }
            Some((srv_h, priv_h, ir_sig_h_opt, ir_h))
        } else {
            for p in [&srv_path, &priv_path, &ir_sig_path, &ir_path] {
                if is_regular_nonempty_file(p) {
                    if let Ok(h) = verify_and_hash_artifact_bytes(p, false, false) {
                        sidecar_writes.push((
                            PathBuf::from(format!("{}.hash", p.display())),
                            format!("{:016x}", h).into_bytes(),
                        ));
                    }
                } else {
                    let _ = fs::remove_file(format!("{}.hash", p.display()));
                }
            }
            None
        };
    let outputs_json = match (c_h_opt, mod_companion_hashes) {
        (Some(c_h), Some((srv_h, priv_h, Some(ir_sig_h), ir_h))) => serde_json::json!({
            "o": [
                format!("{:016x}.olean", olean_h),
                format!("{:016x}.olean.server", srv_h),
                format!("{:016x}.olean.private", priv_h)
            ],
            "m": true,
            "i": format!("{:016x}.ilean", ilean_h),
            "rs": format!("{:016x}.ir.sig", ir_sig_h),
            "r": format!("{:016x}.ir", ir_h),
            "c": format!("{:016x}.c", c_h)
        }),
        (Some(c_h), Some((srv_h, priv_h, None, ir_h))) => serde_json::json!({
            "o": [
                format!("{:016x}.olean", olean_h),
                format!("{:016x}.olean.server", srv_h),
                format!("{:016x}.olean.private", priv_h)
            ],
            "m": true,
            "i": format!("{:016x}.ilean", ilean_h),
            "r": format!("{:016x}.ir", ir_h),
            "c": format!("{:016x}.c", c_h)
        }),
        (Some(c_h), None) => serde_json::json!({
            "o": [format!("{:016x}.olean", olean_h)],
            "m": false,
            "i": format!("{:016x}.ilean", ilean_h),
            "c": format!("{:016x}.c", c_h)
        }),
        (None, _) => serde_json::Value::Null,
    };
    let trace_json = serde_json::json!({
        "synthetic": false,
        "schemaVersion": "2025-09-10",
        "outputs": outputs_json,
        "log": trace_log,
        "inputs": inputs,
        "depHash": format!("{:016x}", dep_hash)
    });
    let trace_path = node.olean_path.with_extension("trace");
    let trace_bytes = serde_json::to_vec(&trace_json)?;
    sidecar_writes.push((trace_path, trace_bytes));
    sidecar_writes.retain(|(dst_p, content)| !regular_file_matches_bytes_0644(dst_p, content));
    if sidecar_writes.is_empty() {
        return Ok(());
    }
    let pid = std::process::id();
    let seq = crate::pack::next_tmp_id();
    let mut staged_pairs: Vec<(PathBuf, PathBuf)> = Vec::with_capacity(sidecar_writes.len());
    for (dst_p, content) in sidecar_writes {
        let Some(parent) = dst_p.parent() else {
            anyhow::bail!("Sidecar destination `{}` has no parent", dst_p.display());
        };
        fs::create_dir_all(parent)?;
        let fname = dst_p
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or("sidecar");
        let tmp_p = parent.join(format!(".turbo_stage_sidecar_{}_{}_{}", pid, seq, fname));
        let write_res: Result<()> = (|| {
            use std::io::Write;
            let mut f = create_fresh_file(&tmp_p)?;
            f.write_all(&content)?;
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt;
                f.set_permissions(fs::Permissions::from_mode(0o644))?;
            }
            Ok(())
        })();
        if let Err(e) = write_res {
            let _ = fs::remove_file(&tmp_p);
            for (sp, _) in &staged_pairs {
                let _ = fs::remove_file(sp);
            }
            return Err(e);
        }
        staged_pairs.push((tmp_p, dst_p));
    }
    for (tmp_p, dst_p) in &staged_pairs {
        if let Err(e) = fs::rename(tmp_p, dst_p) {
            for (sp, dp) in &staged_pairs {
                let _ = fs::remove_file(sp);
                let _ = fs::remove_file(dp);
            }
            return Err(e).with_context(|| {
                format!(
                    "Failed to atomically commit sidecar `{}` -> `{}`",
                    tmp_p.display(),
                    dst_p.display()
                )
            });
        }
    }
    Ok(())
}

pub(crate) fn compute_module_raw_import_dynlibs(
    dag: &ModuleDag,
    node: &ModuleNode,
) -> Vec<PathBuf> {
    let imps = if node.precompile_modules {
        compute_ordered_trans_imports(dag, node)
    } else {
        compute_ordered_precompile_imports(dag, node)
    };
    let mut out = Vec::new();
    let mut visited_libs: HashSet<String> = HashSet::new();
    for imp_name in imps {
        let Some(dn) = dag.nodes.get(&imp_name) else {
            continue;
        };
        if dn.is_exe_target {
            continue;
        }
        if visited_libs.contains(&dn.target_name) {
            continue;
        }
        if !node.is_exe_target && dn.target_name == node.target_name {
            if node.precompile_modules {
                if let Some(so_p) = module_dynlib_so_path(dn) {
                    out.push(so_p);
                }
            }
        } else if node.precompile_modules || dn.precompile_modules {
            visited_libs.insert(dn.target_name.clone());
            if let Some(sl) = dag
                .shared_libs
                .iter()
                .find(|s| s.pkg_root == dn.pkg_root && s.lib_name == dn.target_name)
            {
                out.push(sl.path.clone());
            }
        }
    }
    out
}

pub(super) fn compute_ordered_trans_imports(dag: &ModuleDag, node: &ModuleNode) -> Vec<String> {
    let mut out = Vec::new();
    let mut visited_mods: HashSet<String> = HashSet::new();
    let mut inserted: HashSet<String> = HashSet::new();
    fn walk(
        dag: &ModuleDag,
        cur: &str,
        out: &mut Vec<String>,
        visited_mods: &mut HashSet<String>,
        inserted: &mut HashSet<String>,
    ) {
        if !visited_mods.insert(cur.to_string()) {
            return;
        }
        let Some(dn) = dag.nodes.get(cur) else {
            return;
        };
        let mut seen_local: HashSet<&str> = HashSet::new();
        for imp in &dn.import_specs {
            let m = imp.module.as_str();
            if m != cur && seen_local.insert(m) && dag.nodes.contains_key(m) {
                walk(dag, m, out, visited_mods, inserted);
            }
        }
        if inserted.insert(cur.to_string()) {
            out.push(cur.to_string());
        }
    }
    let mut seen_root: HashSet<&str> = HashSet::new();
    for imp in &node.import_specs {
        let m = imp.module.as_str();
        if m != node.module_name && seen_root.insert(m) && dag.nodes.contains_key(m) {
            walk(dag, m, &mut out, &mut visited_mods, &mut inserted);
        }
    }
    out
}

pub(super) fn compute_ordered_precompile_imports(dag: &ModuleDag, node: &ModuleNode) -> Vec<String> {
    let mut out = Vec::new();
    let mut visited_mods: HashSet<String> = HashSet::new();
    let mut inserted: HashSet<String> = HashSet::new();
    fn walk(
        dag: &ModuleDag,
        cur: &str,
        out: &mut Vec<String>,
        visited_mods: &mut HashSet<String>,
        inserted: &mut HashSet<String>,
    ) {
        if !visited_mods.insert(cur.to_string()) {
            return;
        }
        let Some(dn) = dag.nodes.get(cur) else {
            return;
        };
        let mut seen_local: HashSet<&str> = HashSet::new();
        for imp in &dn.import_specs {
            let m = imp.module.as_str();
            if m != cur && seen_local.insert(m) && dag.nodes.contains_key(m) {
                walk(dag, m, out, visited_mods, inserted);
            }
        }
        if dn.precompile_modules && inserted.insert(cur.to_string()) {
            out.push(cur.to_string());
        }
    }
    let mut seen_root: HashSet<&str> = HashSet::new();
    for imp in &node.import_specs {
        let m = imp.module.as_str();
        if m != node.module_name && seen_root.insert(m) && dag.nodes.contains_key(m) {
            walk(dag, m, &mut out, &mut visited_mods, &mut inserted);
        }
    }
    out
}

pub(super) fn compute_module_dynlib_link_libs(dag: &ModuleDag, node: &ModuleNode) -> Vec<PathBuf> {
    let mut out = Vec::new();
    let mut seen_direct: HashSet<String> = HashSet::new();
    let mut visited_libs: HashSet<String> = HashSet::new();
    for imp in &node.import_specs {
        if imp.module == node.module_name || !seen_direct.insert(imp.module.clone()) {
            continue;
        }
        let Some(dn) = dag.nodes.get(&imp.module) else {
            continue;
        };
        if dn.is_exe_target {
            continue;
        }
        if visited_libs.contains(&dn.target_name) {
            continue;
        }
        if !node.is_exe_target && dn.target_name == node.target_name {
            if let Some(so_p) = module_dynlib_so_path(dn) {
                out.push(so_p);
            }
        } else {
            visited_libs.insert(dn.target_name.clone());
            if let Some(sl) = dag
                .shared_libs
                .iter()
                .find(|s| s.pkg_root == dn.pkg_root && s.lib_name == dn.target_name)
            {
                out.push(sl.path.clone());
            }
        }
    }
    out
}

pub(super) fn compute_shared_lib_link_libs(dag: &ModuleDag, sl: &SharedLibSpec) -> Vec<PathBuf> {
    let mut out = Vec::new();
    let mut visited_libs: HashSet<String> = HashSet::new();
    visited_libs.insert(sl.lib_name.clone());
    let mut seen_imps: HashSet<String> = HashSet::new();
    let mut ordered_imps = Vec::new();
    for local_mod in &sl.local_modules {
        let Some(local_node) = dag.nodes.get(local_mod) else {
            continue;
        };
        for imp in compute_ordered_trans_imports(dag, local_node) {
            if seen_imps.insert(imp.clone()) {
                ordered_imps.push(imp);
            }
        }
    }
    for imp_mod in ordered_imps {
        let Some(dn) = dag.nodes.get(&imp_mod) else {
            continue;
        };
        if dn.is_exe_target {
            continue;
        }
        if visited_libs.insert(dn.target_name.clone()) {
            if let Some(dep_sl) = dag
                .shared_libs
                .iter()
                .find(|s| s.pkg_root == dn.pkg_root && s.lib_name == dn.target_name)
            {
                out.push(dep_sl.path.clone());
            }
        }
    }
    out
}

pub(super) fn mk_load_order_paths(
    dag: &ModuleDag,
    paths: &[PathBuf],
) -> Result<Vec<(PathBuf, bool)>> {
    let mut by_path: HashMap<PathBuf, &SharedLibSpec> = HashMap::new();
    for sl in &dag.shared_libs {
        by_path.insert(sl.path.clone(), sl);
    }
    let mut mod_by_dynlib: HashMap<PathBuf, &ModuleNode> = HashMap::new();
    for n in dag.nodes.values() {
        if let Some(so_p) = module_dynlib_so_path(n) {
            mod_by_dynlib.insert(so_p, n);
        }
    }
    let dynlib_name = |p: &Path| -> String {
        if let Some(sl) = by_path.get(p) {
            sl.stem.clone()
        } else if let Some(mn) = mod_by_dynlib.get(p) {
            lean_mk_module_initialization_stem(&mn.module_name, Some(&mn.pkg_name))
        } else {
            p.file_stem()
                .and_then(|s| s.to_str())
                .unwrap_or_default()
                .to_string()
        }
    };
    let mut visited = HashMap::new();
    let mut order = Vec::new();
    #[allow(clippy::too_many_arguments)]
    fn go(
        dag: &ModuleDag,
        by_path: &HashMap<PathBuf, &SharedLibSpec>,
        mod_by_dynlib: &HashMap<PathBuf, &ModuleNode>,
        dynlib_name: &dyn Fn(&Path) -> String,
        p: &Path,
        visiting: &mut HashSet<String>,
        visited: &mut HashMap<String, PathBuf>,
        order: &mut Vec<(PathBuf, bool)>,
    ) -> Result<()> {
        let name = dynlib_name(p);
        // Lake deduplicates loads by stem. A second provider cannot be
        // represented by that order without silently dropping an input.
        if let Some(first) = visited.get(&name) {
            anyhow::ensure!(
                first == p,
                "Ambiguous native load stem {name}: {} and {}",
                first.display(),
                p.display()
            );
            return Ok(());
        }
        anyhow::ensure!(
            visiting.insert(name.clone()),
            "Cyclic native load at {name}"
        );
        if let Some(sl) = by_path.get(p) {
            for dep_p in compute_shared_lib_link_libs(dag, sl) {
                go(
                    dag,
                    by_path,
                    mod_by_dynlib,
                    dynlib_name,
                    &dep_p,
                    visiting,
                    visited,
                    order,
                )?;
            }
            order.push((sl.path.clone(), sl.is_plugin));
        } else if let Some(mn) = mod_by_dynlib.get(p) {
            for dep_p in compute_module_dynlib_link_libs(dag, mn) {
                go(
                    dag,
                    by_path,
                    mod_by_dynlib,
                    dynlib_name,
                    &dep_p,
                    visiting,
                    visited,
                    order,
                )?;
            }
            order.push((p.to_path_buf(), true));
        } else {
            order.push((p.to_path_buf(), true));
        }
        visiting.remove(&name);
        visited.insert(name, p.to_path_buf());
        Ok(())
    }
    let mut visiting = HashSet::new();
    for p in paths {
        go(
            dag,
            &by_path,
            &mod_by_dynlib,
            &dynlib_name,
            p,
            &mut visiting,
            &mut visited,
            &mut order,
        )?;
    }
    Ok(order)
}

pub(super) fn compute_module_setup_load_order(
    dag: &ModuleDag,
    node: &ModuleNode,
) -> Result<(Vec<PathBuf>, Vec<PathBuf>)> {
    let raw = compute_module_raw_import_dynlibs(dag, node);
    let ordered = mk_load_order_paths(dag, &raw)?;
    let mut dynlibs = Vec::new();
    let mut plugins = Vec::new();
    for (p, is_plugin) in ordered {
        if is_plugin {
            plugins.push(p);
        } else {
            dynlibs.push(p);
        }
    }
    Ok((dynlibs, plugins))
}

/// Setup-JSON import information of modules outside the DAG (dependency packages), keyed by
/// project root, toolchain githash, trust mode, module, and resolved external `.olean`. Every
/// cached module's setup walks its import closure, so a Mathlib project re-resolved each
/// dependency module once per module. Cleared at the start of every native build and with the
/// per-file memos so long-lived daemon/MCP sessions never serve stale dependency metadata.
#[allow(clippy::type_complexity)]
pub(super) static EXT_MODULE_SETUP_INFO_MEMO: OnceLock<
    Mutex<
        HashMap<
            (PathBuf, String, bool, String, Option<PathBuf>),
            Option<(PathBuf, bool, Vec<ParsedImport>)>,
        >,
    >,
> = OnceLock::new();

pub(super) fn build_setup_json(
    cfg: &ProjectConfig,
    dag: &ModuleDag,
    node: &ModuleNode,
    import_dynlib_paths: Option<&[PathBuf]>,
    import_plugin_paths: Option<&[PathBuf]>,
) -> Result<serde_json::Value> {
    let mut setup_options = serde_json::Map::new();
    for (k, v) in &node.lean_options {
        setup_options.insert(
            k.to_lean_string(),
            verification_lake_option(k, v).to_json_value(),
        );
    }
    let (mut dynlibs, mut plugins) = compute_module_setup_load_order(dag, node)?;
    if let Some(paths) = import_dynlib_paths {
        for p in paths {
            if !dynlibs.contains(p) && !plugins.contains(p) {
                dynlibs.push(p.clone());
            }
        }
    }
    if let Some(paths) = import_plugin_paths {
        for p in paths {
            if !plugins.contains(p) {
                plugins.push(p.clone());
            }
        }
    }
    if !dynlibs.is_empty() || !plugins.is_empty() {
        let (shared_ext, needs_lake_shared) = match query_toolchain_native_spec(&cfg.lean_bin) {
            Ok(spec) => (spec.shared_lib_ext(), spec.is_linux || spec.is_osx),
            Err(_) => (
                if cfg!(target_os = "macos") {
                    "dylib"
                } else if cfg!(target_os = "windows") {
                    "dll"
                } else {
                    "so"
                },
                cfg!(target_os = "linux") || cfg!(target_os = "macos"),
            ),
        };
        let lake_shared = cfg
            .toolchain_lib_lean
            .join(format!("libLake_shared.{}", shared_ext));
        if needs_lake_shared && lake_shared.is_file() && !plugins.iter().any(|p| p == &lake_shared)
        {
            plugins.insert(0, lake_shared);
        }
    }
    let non_module = !node.is_module;
    let resolve_ext_mod_info = |m: &str, ext_path: Option<PathBuf>| -> Option<(PathBuf, bool, Vec<ParsedImport>)> {
        let olean_p = ext_path
            .or_else(|| {
                resolve_importable_module_in_package(&cfg.root_pkg, true, m)
                    .or_else(|| {
                        cfg.dep_pkgs
                            .iter()
                            .find_map(|dp| resolve_importable_module_in_package(dp, false, m))
                    })
                    .map(|sp| {
                        sp.build_lib_lean_dir
                            .join(format!("{}.olean", module_name_to_rel_slash(m)))
                    })
            })?;
        let src_opt = resolve_importable_module_in_package(&cfg.root_pkg, true, m)
            .or_else(|| {
                cfg.dep_pkgs
                    .iter()
                    .find_map(|dp| resolve_importable_module_in_package(dp, false, m))
            })
            .map(|sp| sp.src_path);
        let (is_mod, specs) = match src_opt {
            Some(sp) if sp.is_file() => {
                if let Ok(an) = load_source_analysis_cached(&sp) {
                    (an.header.is_module, an.header.import_specs.clone())
                } else {
                    let raw = fs::read_to_string(&sp).unwrap_or_default();
                    let hdr = parse_header_info(&raw);
                    (hdr.is_module, hdr.import_specs)
                }
            }
            _ => (
                PathBuf::from(format!("{}.server", olean_p.display())).is_file(),
                Vec::new(),
            ),
        };
        Some((olean_p, is_mod, specs))
    };
    let resolve_mod_info = |m: &str| -> Option<(PathBuf, bool, Vec<ParsedImport>)> {
        if let Some(dn) = dag.nodes.get(m) {
            return Some((dn.olean_path.clone(), dn.is_module, dn.import_specs.clone()));
        }
        let ext_path = node
            .external_olean_deps
            .iter()
            .find(|(em, _)| em == m)
            .map(|(_, p)| p.clone());
        let memo_key = (
            cfg.root_pkg.pkg_root.clone(),
            cfg.lean_githash.clone(),
            cfg.is_untrusted,
            m.to_string(),
            ext_path.clone(),
        );
        let memo = EXT_MODULE_SETUP_INFO_MEMO.get_or_init(|| Mutex::new(HashMap::new()));
        if let Some(hit) = memo.lock().ok().and_then(|g| g.get(&memo_key).cloned()) {
            return hit;
        }
        let info = resolve_ext_mod_info(m, ext_path);
        if let Ok(mut g) = memo.lock() {
            g.insert(memo_key, info.clone());
        }
        info
    };
    let flat_import_arts = lake_trace_uses_nested_mod_deps(&cfg.toolchain);
    let make_arts = |olean_p: &Path, is_mod: bool, want_all: bool| -> serde_json::Value {
        let olean = olean_p.to_string_lossy().to_string();
        if flat_import_arts {
            if !is_mod {
                serde_json::json!([olean])
            } else {
                let ir = olean_p.with_extension("ir").to_string_lossy().to_string();
                let srv = format!("{}.server", olean_p.display());
                if want_all {
                    serde_json::json!([olean, ir, srv, format!("{}.private", olean_p.display())])
                } else {
                    serde_json::json!([olean, ir, srv])
                }
            }
        } else if !is_mod {
            serde_json::json!([[olean]])
        } else {
            let ir_p = olean_p.with_extension("ir");
            let mut olean_group = vec![olean, format!("{}.server", olean_p.display())];
            if want_all {
                olean_group.push(format!("{}.private", olean_p.display()));
            }
            serde_json::json!([
                olean_group,
                [format!("{}.sig", ir_p.display()), ir_p.to_string_lossy()]
            ])
        }
    };
    let mut import_arts = serde_json::Map::new();
    let mut is_mod_map: HashMap<String, bool> = HashMap::new();
    let mut has_priv_map: HashMap<String, bool> = HashMap::new();
    let mut walk_stack: Vec<(String, bool, bool)> = Vec::new();
    for imp in &node.import_specs {
        if imp.module == node.module_name {
            continue;
        }
        let Some((olean_p, is_mod, _)) = resolve_mod_info(&imp.module) else {
            continue;
        };
        let want_all = non_module || imp.import_all;
        let prev_priv = has_priv_map.get(&imp.module).copied().unwrap_or(false);
        let final_all = want_all || prev_priv;
        if !import_arts.contains_key(&imp.module) || final_all {
            import_arts.insert(imp.module.clone(), make_arts(&olean_p, is_mod, final_all));
            is_mod_map.insert(imp.module.clone(), is_mod);
            has_priv_map.insert(imp.module.clone(), is_mod && final_all);
        }
    }
    for imp in node.import_specs.iter().rev() {
        if imp.module == node.module_name {
            continue;
        }
        let Some((_, _, sub_specs)) = resolve_mod_info(&imp.module) else {
            continue;
        };
        let imp_all = non_module || imp.import_all;
        for sub in sub_specs.iter().rev() {
            if sub.module == imp.module {
                continue;
            }
            let reachable = imp_all || sub.is_exported;
            let c_all = non_module || (imp_all && sub.import_all);
            let c_meta = imp.is_meta || (reachable && sub.is_meta);
            if reachable || c_meta {
                walk_stack.push((sub.module.clone(), c_all, c_meta));
            }
        }
    }
    let mut all_visited: HashSet<String> = HashSet::new();
    let mut meta_visited: HashSet<String> = HashSet::new();
    while let Some((cur, import_all, needs_meta)) = walk_stack.pop() {
        let Some((olean_p, is_mod, sub_specs)) = resolve_mod_info(&cur) else {
            continue;
        };
        let do_all = import_all && !all_visited.contains(&cur);
        let do_meta = needs_meta && !meta_visited.contains(&cur);
        if import_arts.contains_key(&cur) {
            let ex_mod = is_mod_map.get(&cur).copied().unwrap_or(false);
            if !(ex_mod && (do_all || do_meta)) {
                continue;
            }
        }
        if import_all {
            all_visited.insert(cur.clone());
        }
        if needs_meta {
            meta_visited.insert(cur.clone());
        }
        let want_all =
            all_visited.contains(&cur) || has_priv_map.get(&cur).copied().unwrap_or(false);
        import_arts.insert(cur.clone(), make_arts(&olean_p, is_mod, want_all));
        is_mod_map.insert(cur.clone(), is_mod);
        has_priv_map.insert(cur.clone(), is_mod && want_all);
        for sub in sub_specs.iter().rev() {
            if sub.module == cur {
                continue;
            }
            let reachable = import_all || sub.is_exported;
            let child_import_all = non_module || (import_all && sub.import_all);
            let child_needs_meta = needs_meta || (reachable && sub.is_meta);
            if reachable || child_needs_meta {
                walk_stack.push((sub.module.clone(), child_import_all, child_needs_meta));
            }
        }
    }
    let dynlibs_json: Vec<String> = dynlibs
        .iter()
        .map(|p| p.to_string_lossy().to_string())
        .collect();
    let string_plugins =
        matches!(parse_toolchain_major_minor(&cfg.toolchain), Some((4, m)) if m < 31);
    let plugins_json: Vec<serde_json::Value> = plugins
        .iter()
        .map(|p| {
            if string_plugins {
                serde_json::Value::String(p.to_string_lossy().to_string())
            } else {
                serde_json::json!({"path": p.to_string_lossy()})
            }
        })
        .collect();
    Ok(serde_json::json!({
        "name": node.module_name,
        "package": node.pkg_name,
        "isModule": node.is_module,
        "options": setup_options,
        "importArts": import_arts,
        "dynlibs": dynlibs_json,
        "plugins": plugins_json
    }))
}

#[derive(Debug, Clone)]
pub(super) struct ToolchainNativeSpec {
    pub(super) target: String,
    pub(super) is_windows: bool,
    pub(super) is_osx: bool,
    pub(super) is_linux: bool,
    pub(super) c_flags: Vec<String>,
    pub(super) internal_c_flags: Vec<String>,
    pub(super) link_shared_flags: Vec<String>,
    pub(super) internal_linker_flags: Vec<String>,
}

impl ToolchainNativeSpec {
    pub(super) fn shared_lib_ext(&self) -> &'static str {
        if self.is_osx {
            "dylib"
        } else if self.is_windows {
            "dll"
        } else {
            "so"
        }
    }
}

pub(super) type ToolchainNativeCacheKey = (PathBuf, u64, Option<std::time::SystemTime>);

pub(super) static TOOLCHAIN_NATIVE_CACHE: OnceLock<
    Mutex<HashMap<ToolchainNativeCacheKey, ToolchainNativeSpec>>,
> = OnceLock::new();

pub(super) fn cached_toolchain_shared_lib_ext() -> Option<&'static str> {
    let guard = TOOLCHAIN_NATIVE_CACHE.get()?.lock().ok()?;
    guard
        .values()
        .next()
        .map(ToolchainNativeSpec::shared_lib_ext)
}

pub(super) fn query_toolchain_native_spec(lean_bin: &Path) -> Result<ToolchainNativeSpec> {
    let canon_bin = lean_bin
        .canonicalize()
        .unwrap_or_else(|_| lean_bin.to_path_buf());
    let (bin_len, bin_mtime) = fs::metadata(&canon_bin)
        .map(|m| (m.len(), m.modified().ok()))
        .unwrap_or((0, None));
    let cache_key = (canon_bin.clone(), bin_len, bin_mtime);
    let cache = TOOLCHAIN_NATIVE_CACHE.get_or_init(|| Mutex::new(HashMap::new()));
    if let Ok(guard) = cache.lock() {
        if let Some(spec) = guard.get(&cache_key) {
            return Ok(spec.clone());
        }
    }
    const ROOT_SENTINEL: &str = "__TURBO_LEAN_SYSROOT_SENTINEL__";
    let script = [
        "import Lean.Compiler.FFI",
        "def main : IO Unit := do",
        "  IO.println s!\"TARGET\\t{System.Platform.target}\"",
        "  IO.println s!\"IS_WINDOWS\\t{System.Platform.isWindows}\"",
        "  IO.println s!\"IS_OSX\\t{System.Platform.isOSX}\"",
        "  IO.println s!\"IS_LINUX\\t{(System.Platform.target.splitOn \"-\").contains \"linux\"}\"",
        "  for f in Lean.Compiler.FFI.getCFlags'.push \"-Wno-unused-command-line-argument\" do",
        "    IO.println s!\"CFLAG\\t{f}\"",
        &format!("  for f in Lean.Compiler.FFI.getInternalCFlags \"{ROOT_SENTINEL}\" do"),
        "    IO.println s!\"INT_CFLAG\\t{f}\"",
        "  for f in Lean.Compiler.FFI.getLinkerFlags' (linkStatic := false) do",
        "    IO.println s!\"LINK_SHARED\\t{f}\"",
        &format!("  for f in Lean.Compiler.FFI.getInternalLinkerFlags \"{ROOT_SENTINEL}\" do"),
        "    IO.println s!\"INT_LINK\\t{f}\"",
        "",
    ]
    .join("\n");
    let mut query_cmd = Command::new(&canon_bin);
    scrub_untrusted_env(&mut query_cmd);
    query_cmd
        .env("PATH", verifier_path(&canon_bin))
        .env_remove("LEAN_PATH")
        .env_remove("LEAN_SRC_PATH")
        .env_remove("LEAN_SYSROOT")
        .arg("--stdin")
        .arg("--run")
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped());
    let mut child = query_cmd.spawn().with_context(|| {
        format!(
            "Failed to spawn `{}` to query Lean toolchain native C/linker flags",
            canon_bin.display()
        )
    })?;
    if let Some(mut stdin) = child.stdin.take() {
        use std::io::Write;
        stdin.write_all(script.as_bytes()).with_context(|| {
            format!(
                "Failed to pipe native config query into `{}`",
                canon_bin.display()
            )
        })?;
    }
    let out = child.wait_with_output().with_context(|| {
        format!(
            "Failed waiting for `{}` native config query",
            canon_bin.display()
        )
    })?;
    if !out.status.success() {
        anyhow::bail!(
            "`{} --stdin --run` failed querying `Lean.Compiler.FFI` flags: {} {}",
            canon_bin.display(),
            String::from_utf8_lossy(&out.stderr).trim(),
            String::from_utf8_lossy(&out.stdout).trim()
        );
    }
    let stdout = String::from_utf8_lossy(&out.stdout);
    let mut target = None;
    let mut is_windows = None;
    let mut is_osx = None;
    let mut is_linux = None;
    let mut c_flags = Vec::new();
    let mut internal_c_flags = Vec::new();
    let mut link_shared_flags = Vec::new();
    let mut internal_linker_flags = Vec::new();
    for line in stdout.lines() {
        let Some((tag, val)) = line.split_once('\t') else {
            continue;
        };
        match tag {
            "TARGET" => target = Some(val.to_string()),
            "IS_WINDOWS" => is_windows = Some(val == "true"),
            "IS_OSX" => is_osx = Some(val == "true"),
            "IS_LINUX" => is_linux = Some(val == "true"),
            "CFLAG" => c_flags.push(val.to_string()),
            "INT_CFLAG" => internal_c_flags.push(val.to_string()),
            "LINK_SHARED" => link_shared_flags.push(val.to_string()),
            "INT_LINK" => internal_linker_flags.push(val.to_string()),
            _ => {}
        }
    }
    let target = target.filter(|s| !s.is_empty()).ok_or_else(|| {
        anyhow::anyhow!(
            "Toolchain `{}` returned empty `System.Platform.target`",
            canon_bin.display()
        )
    })?;
    let spec = ToolchainNativeSpec {
        target,
        is_windows: is_windows.unwrap_or(cfg!(target_os = "windows")),
        is_osx: is_osx.unwrap_or(cfg!(target_os = "macos")),
        is_linux: is_linux.unwrap_or(cfg!(target_os = "linux")),
        c_flags,
        internal_c_flags,
        link_shared_flags,
        internal_linker_flags,
    };
    if let Ok(mut guard) = cache.lock() {
        guard.insert(cache_key, spec.clone());
    }
    Ok(spec)
}

pub(super) fn validate_cc_outside_workspace(cfg: &ProjectConfig, candidate: &Path) -> Result<PathBuf> {
    let mut resolved = crate::trusted_tools::outside_checkout(candidate, &cfg.root_pkg.pkg_root)?;
    for dp in &cfg.dep_pkgs {
        resolved = crate::trusted_tools::outside_checkout(&resolved, &dp.pkg_root)?;
    }
    Ok(resolved)
}

pub(super) type LakeCcSpec = (PathBuf, Vec<String>, Vec<String>, ToolchainNativeSpec, bool);

pub(super) fn lake_cc_and_flags(cfg: &ProjectConfig) -> Result<LakeCcSpec> {
    const ROOT_SENTINEL: &str = "__TURBO_LEAN_SYSROOT_SENTINEL__";
    let _tools = ToolchainExecutables::from_lean(&cfg.lean_bin)?;
    let canon_lean = cfg
        .lean_bin
        .canonicalize()
        .with_context(|| format!("Cannot resolve `{}`", cfg.lean_bin.display()))?;
    let sysroot = canon_lean
        .parent()
        .and_then(|p| p.parent())
        .ok_or_else(|| {
            anyhow::anyhow!("Cannot derive Lean sysroot from `{}`", canon_lean.display())
        })?
        .canonicalize()
        .with_context(|| {
            format!(
                "Cannot canonicalize Lean sysroot for `{}`",
                canon_lean.display()
            )
        })?;
    let sysroot_bin = sysroot.join("bin");
    let sysroot_str = sysroot.to_string_lossy();
    let spec = query_toolchain_native_spec(&canon_lean)?;
    let bundled_clang = if spec.is_windows {
        sysroot_bin.join("clang.exe")
    } else {
        sysroot_bin.join("clang")
    };
    let non_empty_env = |name: &str| -> Option<String> {
        std::env::var(name)
            .ok()
            .map(|v| v.trim().to_string())
            .filter(|v| !v.is_empty())
    };
    let (cc, custom_cc) = if let Some(lean_cc) = non_empty_env("LEAN_CC") {
        (
            validate_cc_outside_workspace(cfg, Path::new(&lean_cc))?,
            true,
        )
    } else if let Some(nix_cc) = option_env!("TURBO_LEAN_NIX_DEFAULT_CC").filter(|s| !s.is_empty())
    {
        (validate_cc_outside_workspace(cfg, Path::new(nix_cc))?, true)
    } else if bundled_clang.is_file() {
        let canon_clang = bundled_clang.canonicalize().with_context(|| {
            format!(
                "Cannot canonicalize toolchain bundled clang `{}`",
                bundled_clang.display()
            )
        })?;
        anyhow::ensure!(
            canon_clang.starts_with(&sysroot) && canon_clang.parent() == Some(sysroot_bin.as_path()),
            "Toolchain bundled clang `{}` escaped toolchain sysroot `{}`: fail-closed toolchain gate",
            canon_clang.display(),
            sysroot.display()
        );
        let validated = validate_cc_outside_workspace(cfg, &canon_clang)?;
        (validated, false)
    } else if let Some(cc_env) = non_empty_env("CC") {
        (
            validate_cc_outside_workspace(cfg, Path::new(&cc_env))?,
            true,
        )
    } else {
        let sys_cc = ["/usr/bin", "/bin", "/usr/local/bin", "/usr/sbin", "/sbin"]
            .into_iter()
            .find_map(|dir| {
                let cand = Path::new(dir).join("cc");
                let resolved =
                    crate::trusted_tools::system_executable(&cand, &cfg.root_pkg.pkg_root).ok()?;
                for dp in &cfg.dep_pkgs {
                    crate::trusted_tools::system_executable(&resolved, &dp.pkg_root).ok()?;
                }
                Some(resolved)
            })
            .ok_or_else(|| {
                anyhow::anyhow!("No trusted system executable found for fallback C compiler `cc`")
            })?;
        (sys_cc, true)
    };
    let mut cflags = spec.c_flags.clone();
    if !custom_cc {
        cflags.extend(
            spec.internal_c_flags
                .iter()
                .map(|f| f.replace(ROOT_SENTINEL, &sysroot_str)),
        );
    }
    let mut link_flags = vec![
        "-L".to_string(),
        sysroot.join("lib/lean").to_string_lossy().to_string(),
    ];
    if !custom_cc {
        link_flags.extend(
            spec.internal_linker_flags
                .iter()
                .map(|f| f.replace(ROOT_SENTINEL, &sysroot_str)),
        );
    }
    link_flags.extend(spec.link_shared_flags.iter().cloned());
    Ok((cc, cflags, link_flags, spec, custom_cc))
}

pub(super) fn regular_file_matches_bytes_0644(dst_p: &Path, content: &[u8]) -> bool {
    let Ok(meta) = fs::symlink_metadata(dst_p) else {
        return false;
    };
    if !meta.file_type().is_file() || meta.len() != content.len() as u64 {
        return false;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::{MetadataExt, PermissionsExt};
        if meta.nlink() != 1 || (meta.permissions().mode() & 0o777) != 0o644 {
            return false;
        }
    }
    fs::read(dst_p).is_ok_and(|existing| existing == content)
}

pub(super) fn write_file_atomic(dst_p: &Path, content: &[u8]) -> Result<()> {
    if regular_file_matches_bytes_0644(dst_p, content) {
        return Ok(());
    }
    let Some(parent) = dst_p.parent() else {
        anyhow::bail!("Destination `{}` has no parent", dst_p.display());
    };
    fs::create_dir_all(parent)?;
    let pid = std::process::id();
    let seq = crate::pack::next_tmp_id();
    let fname = dst_p
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("native_out");
    let tmp_p = parent.join(format!(".turbo_stage_native_{}_{}_{}", pid, seq, fname));
    let res: Result<()> = (|| {
        use std::io::Write;
        let mut f = create_fresh_file(&tmp_p)?;
        f.write_all(content)?;
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            f.set_permissions(fs::Permissions::from_mode(0o644))?;
        }
        f.sync_all()?;
        Ok(())
    })();
    if let Err(e) = res {
        let _ = fs::remove_file(&tmp_p);
        return Err(e);
    }
    fs::rename(&tmp_p, dst_p).with_context(|| {
        let _ = fs::remove_file(&tmp_p);
        format!(
            "Failed to atomically commit `{}` -> `{}`",
            tmp_p.display(),
            dst_p.display()
        )
    })?;
    Ok(())
}

/// Atomically write an ephemeral, rebuildable `.lake/build` sidecar (`.hash`, `.trace`,
/// `.setup.json`, `.rsp`) via fresh temp file + `0o644` + `fs::rename`, omitting per-file
/// `fsync`. Never use for durable store state, CAS blobs, SQLite, or `.turbo_verified_sources.json`
/// manifests (which must continue using `write_file_atomic` with `sync_all()`).
pub(super) fn write_ephemeral_sidecar_atomic(dst_p: &Path, content: &[u8]) -> Result<()> {
    if regular_file_matches_bytes_0644(dst_p, content) {
        return Ok(());
    }
    let Some(parent) = dst_p.parent() else {
        anyhow::bail!("Sidecar destination `{}` has no parent", dst_p.display());
    };
    fs::create_dir_all(parent)?;
    let pid = std::process::id();
    let seq = crate::pack::next_tmp_id();
    let fname = dst_p
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("sidecar");
    let tmp_p = parent.join(format!(".turbo_stage_ephem_{}_{}_{}", pid, seq, fname));
    let res: Result<()> = (|| {
        use std::io::Write;
        let mut f = create_fresh_file(&tmp_p)?;
        f.write_all(content)?;
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            f.set_permissions(fs::Permissions::from_mode(0o644))?;
        }
        Ok(())
    })();
    if let Err(e) = res {
        let _ = fs::remove_file(&tmp_p);
        return Err(e);
    }
    fs::rename(&tmp_p, dst_p).with_context(|| {
        let _ = fs::remove_file(&tmp_p);
        format!(
            "Failed to atomically commit sidecar `{}` -> `{}`",
            tmp_p.display(),
            dst_p.display()
        )
    })?;
    Ok(())
}

pub(super) fn write_rsp_file(rsp_path: &Path, args: &[String]) -> Result<()> {
    let mut body = String::new();
    for arg in args {
        let escaped = arg.replace('\\', "\\\\").replace('"', "\\\"");
        body.push('"');
        body.push_str(&escaped);
        body.push_str("\"\n");
    }
    write_ephemeral_sidecar_atomic(rsp_path, body.as_bytes())
}

pub(super) fn write_native_facet_trace(
    trace_path: &Path,
    outputs: serde_json::Value,
    inputs: serde_json::Value,
) -> Result<()> {
    let dep_hash = lake_input_hash(&inputs)?;
    let trace = serde_json::json!({
        "synthetic": false,
        "schemaVersion": "2025-09-10",
        "outputs": outputs,
        "log": [],
        "inputs": inputs,
        "depHash": format!("{:016x}", dep_hash)
    });
    write_ephemeral_sidecar_atomic(trace_path, &serde_json::to_vec(&trace)?)
}

pub(super) fn build_module_co_export(cfg: &ProjectConfig, node: &ModuleNode) -> Result<PathBuf> {
    let co_path = module_co_export_path(node);
    let Some(parent) = co_path.parent() else {
        anyhow::bail!("`.c.o.export` path `{}` has no parent", co_path.display());
    };
    fs::create_dir_all(parent)?;
    let (cc, cflags, _link_flags, toolchain_native, _custom_cc) = lake_cc_and_flags(cfg)?;
    let sysroot = cfg
        .lean_bin
        .canonicalize()
        .with_context(|| format!("Cannot resolve `{}`", cfg.lean_bin.display()))?
        .parent()
        .and_then(|p| p.parent())
        .map(|p| p.to_path_buf())
        .ok_or_else(|| anyhow::anyhow!("Cannot derive Lean sysroot"))?;
    let Some(co_fname) = co_path.file_name() else {
        anyhow::bail!(
            "`.c.o.export` path `{}` has no file name",
            co_path.display()
        );
    };
    let pid = std::process::id();
    let seq = crate::pack::next_tmp_id();
    let tmp_dir = parent.join(format!(".turbo_tmp_co_dir_{}_{}", pid, seq));
    fs::create_dir(&tmp_dir).with_context(|| {
        format!(
            "Failed to create private staging directory `{}` for `{}`",
            tmp_dir.display(),
            co_path.display()
        )
    })?;
    let tmp_co = tmp_dir.join(co_fname);
    let co_res: Result<Vec<u8>> = (|| {
        let mut cmd = Command::new(&cc);
        scrub_untrusted_env(&mut cmd);
        cmd.env("PATH", verifier_path(&cfg.lean_bin))
            .arg("-c")
            .arg("-o")
            .arg(&tmp_co)
            .arg(&node.c_path)
            .arg("-I")
            .arg(sysroot.join("include"));
        for flag in &cflags {
            cmd.arg(flag);
        }
        cmd.arg("-O3").arg("-DNDEBUG").arg("-DLEAN_EXPORTING");
        let out = cmd.output().with_context(|| {
            format!(
                "Failed to spawn clang for `.c.o.export` of `{}`",
                node.module_name
            )
        })?;
        if !out.status.success() {
            anyhow::bail!(
                "clang failed building `.c.o.export` for `{}`: {}",
                node.module_name,
                String::from_utf8_lossy(&out.stderr)
            );
        }
        let co_bytes = fs::read(&tmp_co)
            .with_context(|| format!("Failed to read staged `{}`", tmp_co.display()))?;
        fs::rename(&tmp_co, &co_path)
            .with_context(|| format!("Failed to commit `{}`", co_path.display()))?;
        Ok(co_bytes)
    })();
    let _ = fs::remove_dir_all(&tmp_dir);
    let co_bytes = co_res?;
    let co_h = lake_hash_bytes(&co_bytes);
    write_ephemeral_sidecar_atomic(
        &PathBuf::from(format!("{}.hash", co_path.display())),
        format!("{:016x}", co_h).as_bytes(),
    )?;
    let c_bytes = fs::read(&node.c_path)?;
    let c_h = lake_hash_bytes(&c_bytes);
    let ver_short = cfg
        .toolchain
        .rsplit(':')
        .next()
        .unwrap_or(&cfg.toolchain)
        .trim_start_matches('v');
    let lean_cap = format!("Lean {}, commit {}", ver_short, cfg.lean_githash);
    let lean_gh_h = lake_hash_bytes(cfg.lean_githash.as_bytes());
    let platform = toolchain_native.target.clone();
    let platform_h = lake_hash_bytes(platform.as_bytes());
    let trace_args = ["-O3", "-DNDEBUG", "-DLEAN_EXPORTING"];
    let trace_args_cap = format!("traceArgs: #[{}]", trace_args.join(", "));
    let trace_args_h = trace_args.iter().fold(1723u64, |acc, a| {
        lake_mix_hash(acc, lake_hash_bytes(a.as_bytes()))
    });
    let inputs = serde_json::json!([
        [
            format!("{}:c", node.module_name),
            [
                [node.c_path.to_string_lossy(), format!("{:016x}", c_h)],
                [lean_cap, format!("{:016x}", lean_gh_h)]
            ]
        ],
        [lean_cap, format!("{:016x}", lean_gh_h)],
        [trace_args_cap, format!("{:016x}", trace_args_h)],
        [platform, format!("{:016x}", platform_h)]
    ]);
    write_native_facet_trace(
        &PathBuf::from(format!("{}.trace", co_path.display())),
        serde_json::json!(format!("{:016x}.o", co_h)),
        inputs,
    )?;
    Ok(co_path)
}

pub(super) fn native_link_package_roots(dag: &ModuleDag, so_path: &Path) -> Result<BTreeSet<PathBuf>> {
    let mut roots = BTreeSet::new();
    let mut pending = Vec::new();
    if let Some(sl) = dag.shared_libs.iter().find(|s| s.path == so_path) {
        roots.insert(sl.pkg_root.clone());
        pending.extend(sl.local_modules.iter().cloned());
    } else if let Some(node) = dag
        .nodes
        .values()
        .find(|n| module_dynlib_so_path(n).as_deref() == Some(so_path))
    {
        pending.push(node.module_name.clone());
    } else {
        anyhow::bail!(
            "No owning package for shared object `{}`",
            so_path.display()
        );
    }
    let mut visited = HashSet::new();
    while let Some(name) = pending.pop() {
        if !visited.insert(name.clone()) {
            continue;
        }
        let node = dag
            .nodes
            .get(&name)
            .with_context(|| format!("Missing native dependency `{name}`"))?;
        roots.insert(node.pkg_root.clone());
        for (_, path) in &node.external_olean_deps {
            if let Some(root) = infer_pkg_root_from_artifact_path(path) {
                roots.insert(root);
            }
        }
        pending.extend(node.direct_dag_deps.iter().cloned());
    }
    Ok(roots)
}

pub(super) fn build_shared_object(
    cfg: &ProjectConfig,
    dag: &ModuleDag,
    so_path: &Path,
    link_objs: &[PathBuf],
    link_libs: &[PathBuf],
) -> Result<()> {
    let Some(parent) = so_path.parent() else {
        anyhow::bail!("Shared object path `{}` has no parent", so_path.display());
    };
    fs::create_dir_all(parent)?;
    let (cc, _cflags, link_flags, toolchain_native, _custom_cc) = lake_cc_and_flags(cfg)?;
    let mut rsp_args: Vec<String> = link_objs
        .iter()
        .map(|p| p.to_string_lossy().to_string())
        .collect();
    let native_roots = native_link_package_roots(dag, so_path)?;
    for pkg in std::iter::once(&cfg.root_pkg)
        .chain(&cfg.dep_pkgs)
        .filter(|p| native_roots.contains(&p.pkg_root))
    {
        for ext in &pkg.extern_libs {
            let path = ext
                .static_artifact_path
                .as_ref()
                .context("Missing materialized native archive")?;
            let digest = blake3::hash(&fs::read(path)?).to_hex().to_string();
            anyhow::ensure!(
                ext.static_artifact_blake3.as_ref() == Some(&digest),
                "Native archive changed after materialization: {}",
                path.display()
            );
            rsp_args.push(path.to_string_lossy().into_owned());
        }
    }
    if toolchain_native.is_windows {
        let mut by_path: HashMap<PathBuf, &SharedLibSpec> = HashMap::new();
        for sl in &dag.shared_libs {
            by_path.insert(sl.path.clone(), sl);
        }
        let mut mod_by_dynlib: HashMap<PathBuf, &ModuleNode> = HashMap::new();
        for n in dag.nodes.values() {
            if let Some(so_p) = module_dynlib_so_path(n) {
                mod_by_dynlib.insert(so_p, n);
            }
        }
        let mut visited: HashSet<PathBuf> = HashSet::new();
        let mut order: Vec<PathBuf> = Vec::new();
        fn mk_link_order(
            dag: &ModuleDag,
            by_path: &HashMap<PathBuf, &SharedLibSpec>,
            mod_by_dynlib: &HashMap<PathBuf, &ModuleNode>,
            p: &Path,
            visiting: &mut HashSet<PathBuf>,
            visited: &mut HashSet<PathBuf>,
            order: &mut Vec<PathBuf>,
        ) -> Result<()> {
            order.push(p.to_path_buf());
            if visited.contains(p) {
                return Ok(());
            }
            if !visiting.insert(p.to_path_buf()) {
                anyhow::bail!("library dependency cycle involving `{}`", p.display());
            }
            visited.insert(p.to_path_buf());
            let deps = if let Some(sl) = by_path.get(p) {
                compute_shared_lib_link_libs(dag, sl)
            } else if let Some(mn) = mod_by_dynlib.get(p) {
                compute_module_dynlib_link_libs(dag, mn)
            } else {
                Vec::new()
            };
            for dep_p in deps {
                mk_link_order(
                    dag,
                    by_path,
                    mod_by_dynlib,
                    &dep_p,
                    visiting,
                    visited,
                    order,
                )?;
            }
            visiting.remove(p);
            Ok(())
        }
        for p in link_libs {
            let mut visiting = HashSet::new();
            mk_link_order(
                dag,
                &by_path,
                &mod_by_dynlib,
                p,
                &mut visiting,
                &mut visited,
                &mut order,
            )?;
        }
        for p in &order {
            if let Some(dir) = p.parent() {
                rsp_args.push(format!("-L{}", dir.display()));
            }
            if let Some(sl) = by_path.get(p) {
                rsp_args.push(format!("-l{}", sl.stem));
            } else if let Some(mn) = mod_by_dynlib.get(p) {
                let stem = lean_mk_module_initialization_stem(&mn.module_name, Some(&mn.pkg_name));
                rsp_args.push(format!("-l{}", stem));
            } else if let Some(stem) = p.file_stem().and_then(|s| s.to_str()) {
                let name = if toolchain_native.is_windows {
                    stem
                } else {
                    stem.strip_prefix("lib").unwrap_or(stem)
                };
                rsp_args.push(format!("-l{}", name));
            }
        }
    }
    rsp_args.extend(link_flags);
    let rsp_path = PathBuf::from(format!("{}.rsp", so_path.display()));
    write_rsp_file(&rsp_path, &rsp_args)?;
    let ext = toolchain_native.shared_lib_ext();
    let Some(so_fname) = so_path.file_name() else {
        anyhow::bail!(
            "Shared object path `{}` has no file name",
            so_path.display()
        );
    };
    let pid = std::process::id();
    let seq = crate::pack::next_tmp_id();
    let tmp_dir = parent.join(format!(".turbo_tmp_so_dir_{}_{}", pid, seq));
    fs::create_dir(&tmp_dir).with_context(|| {
        format!(
            "Failed to create private staging directory `{}` for `{}`",
            tmp_dir.display(),
            so_path.display()
        )
    })?;
    let tmp_so = tmp_dir.join(so_fname);
    let link_res: Result<Vec<u8>> = (|| {
        let mut cmd = Command::new(&cc);
        scrub_untrusted_env(&mut cmd);
        cmd.env("PATH", verifier_path(&cfg.lean_bin)).arg("-shared");
        if toolchain_native.is_osx {
            cmd.arg("-install_name").arg(so_path);
        }
        cmd.arg("-o")
            .arg(&tmp_so)
            .arg(format!("@{}", rsp_path.display()));
        let out = cmd.output().with_context(|| {
            format!(
                "Failed to spawn clang for shared library `{}`",
                so_path.display()
            )
        })?;
        if !out.status.success() {
            anyhow::bail!(
                "clang failed linking `{}`: {}",
                so_path.display(),
                String::from_utf8_lossy(&out.stderr)
            );
        }
        let so_bytes = fs::read(&tmp_so)
            .with_context(|| format!("Failed to read staged `{}`", tmp_so.display()))?;
        fs::rename(&tmp_so, so_path)
            .with_context(|| format!("Failed to commit `{}`", so_path.display()))?;
        Ok(so_bytes)
    })();
    let _ = fs::remove_dir_all(&tmp_dir);
    let so_bytes = link_res?;
    let so_h = lake_hash_bytes(&so_bytes);
    write_ephemeral_sidecar_atomic(
        &PathBuf::from(format!("{}.hash", so_path.display())),
        format!("{:016x}", so_h).as_bytes(),
    )?;
    let mut obj_entries = Vec::new();
    for p in link_objs {
        let h = verify_and_hash_artifact_bytes(p, true, true)?;
        obj_entries.push(serde_json::json!([
            p.to_string_lossy(),
            format!("{:016x}", h)
        ]));
    }
    let mut lib_entries: Vec<serde_json::Value> = Vec::new();
    for p in link_libs {
        let h = verify_and_hash_artifact_bytes(p, true, true)?;
        lib_entries.push(serde_json::json!([
            p.to_string_lossy(),
            format!("{:016x}", h)
        ]));
    }
    let link_libs_json = if lib_entries.is_empty() {
        serde_json::Value::String("00000000000006bb".to_string())
    } else {
        serde_json::Value::Array(lib_entries)
    };
    let ver_short = cfg
        .toolchain
        .rsplit(':')
        .next()
        .unwrap_or(&cfg.toolchain)
        .trim_start_matches('v');
    let lean_cap = format!("Lean {}, commit {}", ver_short, cfg.lean_githash);
    let lean_gh_h = lake_hash_bytes(cfg.lean_githash.as_bytes());
    let platform = toolchain_native.target.clone();
    let platform_h = lake_hash_bytes(platform.as_bytes());
    let inputs = serde_json::json!([
        ["linkObjs", obj_entries],
        ["linkLibs", link_libs_json],
        ["traceArgs: #[]", "00000000000006bb"],
        [lean_cap, format!("{:016x}", lean_gh_h)],
        [platform, format!("{:016x}", platform_h)]
    ]);
    write_native_facet_trace(
        &PathBuf::from(format!("{}.trace", so_path.display())),
        serde_json::json!(format!("{:016x}.{}", so_h, ext)),
        inputs,
    )?;
    Ok(())
}

pub(super) fn build_wave_native_artifacts(
    cfg: &ProjectConfig,
    dag: &ModuleDag,
    canon_project_dir: &Path,
    wave: &[String],
    preserve_project: bool,
    completed_mods: &HashSet<String>,
    built_shared_libs: &mut HashSet<(PathBuf, String)>,
) -> Result<()> {
    if preserve_project {
        return Ok(());
    }
    for mod_name in wave {
        let Some(node) = dag.nodes.get(mod_name) else {
            continue;
        };
        if package_is_read_only(canon_project_dir, &node.pkg_root) {
            continue;
        }
        if node.needs_co_export {
            build_module_co_export(cfg, node)?;
        }
        if node.needs_dynlib {
            if let Some(so_path) = module_dynlib_so_path(node) {
                let co_path = module_co_export_path(node);
                let link_libs = compute_module_dynlib_link_libs(dag, node);
                build_shared_object(cfg, dag, &so_path, &[co_path], &link_libs)?;
            }
        }
    }
    for sl in &dag.shared_libs {
        let key = (sl.pkg_root.clone(), sl.lib_name.clone());
        if built_shared_libs.contains(&key) {
            continue;
        }
        if !sl.local_modules.iter().all(|m| completed_mods.contains(m)) {
            continue;
        }
        let Some(pkg) = std::iter::once(&cfg.root_pkg)
            .chain(&cfg.dep_pkgs)
            .find(|p| p.pkg_root == sl.pkg_root)
        else {
            continue;
        };
        if package_is_read_only(canon_project_dir, &pkg.pkg_root) {
            built_shared_libs.insert(key);
            continue;
        }
        let mut link_objs = Vec::with_capacity(sl.local_modules.len());
        for m in &sl.local_modules {
            if let Some(mn) = dag.nodes.get(m) {
                link_objs.push(module_co_export_path(mn));
            }
        }
        let link_libs = compute_shared_lib_link_libs(dag, sl);
        build_shared_object(cfg, dag, &sl.path, &link_objs, &link_libs)?;
        built_shared_libs.insert(key);
    }
    Ok(())
}

pub(super) static PUBLISH_LOCK: OnceLock<Mutex<()>> = OnceLock::new();

/// `#436` / P7: a package outside the project being built (e.g. `require x from "../x"`) or one
/// that opts out of worktree linking is read-only. Its Lake-built artifacts may be reused, but
/// nothing is compiled, published, wiped or locked under its `.lake`.
pub(super) fn package_is_read_only(canon_project_dir: &Path, pkg_root: &Path) -> bool {
    !pkg_root.starts_with(canon_project_dir)
        || crate::lake_build::worktree_auto_link_disabled(pkg_root)
}

/// Error for a module of a read-only package that would need a rebuild.
pub(super) fn read_only_package_rebuild_error(
    canon_project_dir: &Path,
    node: &ModuleNode,
    what: &str,
) -> anyhow::Error {
    let diag = if !node.olean_path.is_file() {
        "missing `.olean`"
    } else if !node.olean_path.with_extension("trace").is_file() {
        "missing Lake `.trace`"
    } else if node.needs_c && !node.c_path.is_file() {
        "missing `.c` sidecar required by native/executable target"
    } else {
        "source, sidecar, or trace/manifest digest mismatch"
    };
    if node.pkg_root.starts_with(canon_project_dir) {
        anyhow::anyhow!(
            "Worktree opt-out prevents {what} `{}` ({diag}); build with Lake first",
            node.module_name
        )
    } else {
        anyhow::anyhow!(
            "Dependency `{}` at `{}` is outside this project, so turbo-lean never compiles or publishes into it, and its module `{}` is stale or unbuilt: run `lake build {}` in `{}` first ({diag})",
            node.pkg_name,
            node.pkg_root.display(),
            node.module_name,
            node.target_name,
            node.pkg_root.display()
        )
    }
}

pub(super) fn acquire_publish_flock_mode(
    pkg_root: &Path,
    exclusive: bool,
    preserve_lake: bool,
) -> Result<crate::shm_cache::PublishFlockGuard> {
    if exclusive {
        clear_search_dir_canonical_memo();
    }
    crate::shm_cache::acquire_publish_flock(pkg_root, exclusive, preserve_lake).with_context(|| {
        format!(
            "Failed to acquire publication flock for `{}`",
            pkg_root.display()
        )
    })
}

pub(super) fn acquire_publish_flock(
    pkg_root: &Path,
    preserve_lake: bool,
) -> Result<crate::shm_cache::PublishFlockGuard> {
    acquire_publish_flock_mode(pkg_root, true, preserve_lake)
}

#[derive(Clone, Debug)]
pub(super) struct BackupRecord {
    pub(super) dst_path: PathBuf,
    pub(super) backup_file: Option<(PathBuf, blake3::Hash, u64)>,
}

/// Create a staging/backup file at a predictable path without following anything already
/// there: a planted symlink is removed (not its target), then the file is created exclusively.
pub(super) fn create_fresh_file(p: &Path) -> std::io::Result<fs::File> {
    if fs::symlink_metadata(p).is_ok() {
        fs::remove_file(p)?;
    }
    let mut opts = fs::OpenOptions::new();
    opts.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.custom_flags(libc::O_NOFOLLOW);
    }
    opts.open(p)
}

pub(super) fn sync_slean_untrusted_marker_locked(node: &ModuleNode, keep_marked: bool) -> Result<()> {
    let marker = node.olean_path.with_extension("turbo_slean_untrusted");
    let lock = PUBLISH_LOCK.get_or_init(|| Mutex::new(()));
    let _guard = lock.lock().map_err(|_| anyhow::anyhow!("Module artifact publication mutex poisoned"))?;
    let _flock = acquire_publish_flock(&node.pkg_root, false)?;
    if keep_marked {
        write_ephemeral_sidecar_atomic(&marker, b"1\n")
    } else {
        crate::db::remove_artifact(&node.pkg_root, &marker)
    }
}
pub(super) fn sync_parent_dir(p: &Path) -> Result<()> {
    #[cfg(unix)]
    if let Some(parent) = p.parent() {
        let df = fs::File::open(parent).with_context(|| {
            format!(
                "Failed to open parent directory `{}` for fsync",
                parent.display()
            )
        })?;
        crate::db::durability_barrier(&df)
            .with_context(|| format!("Failed to fsync parent directory `{}`", parent.display()))?;
    }
    #[cfg(not(unix))]
    let _ = p;
    Ok(())
}

/// Defer the parent-dir barrier of `p` into the active build-local batch (deduped, flushed once
/// at build end as a disposable `BuildOutputDir` entry whose ENOENT is skipped); immediate
/// barrier when no open batch is running.
pub(super) fn defer_sync_parent_dir(p: &Path) -> Result<()> {
    #[cfg(unix)]
    if let Some(parent) = p.parent() {
        if crate::db::defer_build_output_dir_sync(parent) { return Ok(()); }
        return sync_parent_dir(p);
    }
    #[cfg(not(unix))]
    let _ = p;
    Ok(())
}

pub(super) fn write_verified_copy_or_link(
    src_p: &Path,
    target_p: &Path,
    try_rename: bool,
    try_hard_link: bool,
) -> Result<(blake3::Hash, u64)> {
    let src_bytes =
        fs::read(src_p).with_context(|| format!("Failed to read `{}`", src_p.display()))?;
    let expected_len = src_bytes.len() as u64;
    let expected_hash = blake3::hash(&src_bytes);
    if fs::symlink_metadata(target_p).is_ok() {
        fs::remove_file(target_p).with_context(|| {
            format!(
                "Failed to remove pre-existing staging/backup file `{}`",
                target_p.display()
            )
        })?;
    }
    let linked_or_renamed = (try_rename && fs::rename(src_p, target_p).is_ok())
        || (try_hard_link && fs::hard_link(src_p, target_p).is_ok());
    if !linked_or_renamed {
        use std::io::Write;
        let mut f = create_fresh_file(target_p)
            .with_context(|| format!("Failed to create `{}`", target_p.display()))?;
        f.write_all(&src_bytes)
            .with_context(|| format!("Failed to write `{}`", target_p.display()))?;
        f.sync_all()
            .with_context(|| format!("Failed to fsync `{}`", target_p.display()))?;
    }
    let sym = fs::symlink_metadata(target_p)
        .with_context(|| format!("Failed to stat `{}`", target_p.display()))?;
    if sym.file_type().is_symlink() || !sym.file_type().is_file() || sym.len() != expected_len {
        anyhow::bail!(
            "Verified file check failed for `{}` (len={}, expected={})",
            target_p.display(),
            sym.len(),
            expected_len
        );
    }
    let written_bytes = fs::read(target_p).with_context(|| {
        format!(
            "Failed to re-read `{}` for verification",
            target_p.display()
        )
    })?;
    if blake3::hash(&written_bytes) != expected_hash {
        anyhow::bail!("Verified file BLAKE3 mismatch for `{}`", target_p.display());
    }
    defer_sync_parent_dir(target_p)?;
    Ok((expected_hash, expected_len))
}

pub(super) fn rollback_publish_state(
    node: &ModuleNode,
    had_valid_pre_publish_set: bool,
    staged_renames: &[(PathBuf, PathBuf)],
    backups: &[BackupRecord],
) -> Result<()> {
    let mut errs: Vec<String> = Vec::new();
    for (stage_p, _) in staged_renames {
        match fs::symlink_metadata(stage_p) {
            Ok(_) => {
                if let Err(e) = fs::remove_file(stage_p) {
                    errs.push(format!(
                        "failed to remove staged file `{}`: {}",
                        stage_p.display(),
                        e
                    ));
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => {
                errs.push(format!(
                    "failed to stat staged file `{}`: {}",
                    stage_p.display(),
                    e
                ));
            }
        }
    }
    for rec in backups {
        match &rec.backup_file {
            Some((backup_p, expected_hash, expected_len)) => {
                let restore_res: Result<()> = (|| {
                    use std::os::unix::fs::MetadataExt;
                    let backup_id = fs::symlink_metadata(backup_p)
                        .ok()
                        .and_then(|m| m.file_type().is_file().then_some((m.dev(), m.ino())));
                    if fs::rename(backup_p, &rec.dst_path).is_err() {
                        write_verified_copy_or_link(backup_p, &rec.dst_path, false, false)?;
                        fs::remove_file(backup_p).with_context(|| {
                            format!(
                                "Failed to remove backup file `{}` after copy restore",
                                backup_p.display()
                            )
                        })?;
                    }
                    // A backup that hardlinks an untouched destination turns `rename` into a
                    // POSIX same-file no-op, leaving the `.turbo_backup_*` link behind: unlink
                    // it when the link still carries its recorded `(dev, ino)` identity.
                    if let Some((bdev, bino)) = backup_id {
                        if fs::symlink_metadata(backup_p).is_ok_and(|m| (m.dev(), m.ino()) == (bdev, bino)) {
                            if let Err(e) = fs::remove_file(backup_p) {
                                anyhow::ensure!(
                                    e.kind() == std::io::ErrorKind::NotFound,
                                    "Failed to remove no-op-rename backup file `{}`: {e}",
                                    backup_p.display()
                                );
                            }
                        }
                    }
                    let sym = fs::symlink_metadata(&rec.dst_path)?;
                    if sym.file_type().is_symlink()
                        || !sym.file_type().is_file()
                        || sym.len() != *expected_len
                    {
                        anyhow::bail!(
                            "restored artifact `{}` failed size/type check",
                            rec.dst_path.display()
                        );
                    }
                    let restored_bytes = fs::read(&rec.dst_path)?;
                    if blake3::hash(&restored_bytes) != *expected_hash {
                        anyhow::bail!(
                            "restored artifact `{}` failed BLAKE3 verification",
                            rec.dst_path.display()
                        );
                    }
                    sync_parent_dir(&rec.dst_path)?;
                    Ok(())
                })();
                if let Err(e) = restore_res {
                    errs.push(format!(
                        "failed to restore `{}` from `{}`: {}",
                        rec.dst_path.display(),
                        backup_p.display(),
                        e
                    ));
                }
            }
            None => match fs::symlink_metadata(&rec.dst_path) {
                Ok(sym) if sym.file_type().is_file() || sym.file_type().is_symlink() => {
                    if let Err(e) = fs::remove_file(&rec.dst_path) {
                        errs.push(format!(
                            "failed to remove newly placed destination `{}` during rollback: {}",
                            rec.dst_path.display(),
                            e
                        ));
                    }
                }
                Ok(_) => {}
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
                Err(e) => {
                    errs.push(format!(
                        "failed to stat destination `{}` during rollback: {}",
                        rec.dst_path.display(),
                        e
                    ));
                }
            },
        }
    }
    if errs.is_empty()
        && had_valid_pre_publish_set
        && !validate_materialized_module_artifacts(node, false)
    {
        errs.push(format!(
            "post-rollback artifact set validation failed for module `{}`",
            node.module_name
        ));
    }
    if !errs.is_empty() {
        // A blocked destination can also prevent cleanup. Report both failures.
        if let Err(e) = wipe_existing_module_artifacts(node) {
            errs.push(format!("artifact cleanup failed: {e:#}"));
        }
        anyhow::bail!(
            "publication state potentially inconsistent for module `{}` (unverified rollback errors: {})",
            node.module_name,
            errs.join("; ")
        );
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
pub(super) fn publish_module_artifacts_atomic(
    tmp_dir: &Path,
    node: &ModuleNode,
    tmp_olean: &Path,
    tmp_ilean: &Path,
    tmp_srv: &Path,
    tmp_priv: &Path,
    tmp_ir: &Path,
    tmp_ir_sig: &Path,
    tmp_c: &Path,
) -> Result<()> {
    let lock = PUBLISH_LOCK.get_or_init(|| Mutex::new(()));
    let _guard = lock
        .lock()
        .map_err(|_| anyhow::anyhow!("Module artifact publication mutex poisoned"))?;
    let _flock_guard = acquire_publish_flock(&node.pkg_root, false)?;
    clear_search_dir_canonical_memo();
    let had_valid_pre_publish_set = validate_materialized_module_artifacts(node, false);
    let dst_srv = PathBuf::from(format!("{}.server", node.olean_path.display()));
    let dst_priv = PathBuf::from(format!("{}.private", node.olean_path.display()));
    let dst_ir = node.olean_path.with_extension("ir");
    let dst_ir_sig = PathBuf::from(format!("{}.sig", dst_ir.display()));
    let dst_ltar = node.c_path.with_extension("ltar");
    let dst_bc = node.c_path.with_extension("bc");
    let dst_ltar_hash = PathBuf::from(format!("{}.hash", dst_ltar.display()));
    let dst_bc_hash = PathBuf::from(format!("{}.hash", dst_bc.display()));
    let dst_slean = node.olean_path.with_extension("turbo_slean_untrusted");
    let tmp_ltar = tmp_c.with_extension("ltar");
    let tmp_bc = tmp_c.with_extension("bc");
    let tmp_ltar_hash = PathBuf::from(format!("{}.hash", tmp_ltar.display()));
    let tmp_bc_hash = PathBuf::from(format!("{}.hash", tmp_bc.display()));
    let tmp_slean = tmp_olean.with_extension("turbo_slean_untrusted");
    let mark_slean = tmp_slean.is_file();
    let pairs: [(&Path, &Path, bool); 12] = [
        (&tmp_slean, &dst_slean, mark_slean),
        (tmp_olean, &node.olean_path, true),
        (tmp_ilean, &node.ilean_path, true),
        (tmp_srv, &dst_srv, node.is_module),
        (tmp_priv, &dst_priv, node.is_module),
        (tmp_ir, &dst_ir, node.is_module),
        (
            tmp_ir_sig,
            &dst_ir_sig,
            node.is_module && olean_requires_ir_sig(tmp_olean),
        ),
        (tmp_c, &node.c_path, node.needs_c),
        (&tmp_ltar, &dst_ltar, false),
        (&tmp_ltar_hash, &dst_ltar_hash, false),
        (&tmp_bc, &dst_bc, false),
        (&tmp_bc_hash, &dst_bc_hash, false),
    ];
    let pid = std::process::id();
    let seq = crate::pack::next_tmp_id();
    let mut staged_renames: Vec<(PathBuf, PathBuf)> = Vec::new();
    let mut backups: Vec<BackupRecord> = Vec::new();
    let mut stale_to_remove: Vec<PathBuf> = Vec::new();

    // Phase 1: Stage & verify all produced files into sibling `.turbo_stage_*` files in destination directories,
    // and back up ALL pre-existing regular destination files (both kept and stale-to-remove) into verified
    // `.turbo_backup_*` files (with `sync_all`, size, and BLAKE3 verification) for transactional rollback.
    let stage_res: Result<()> = (|| {
        for (src_p, dst_p, should_keep) in pairs {
            let dst_parent = dst_p.parent().ok_or_else(|| {
                anyhow::anyhow!("Destination artifact `{}` has no parent", dst_p.display())
            })?;
            fs::create_dir_all(dst_parent)?;
            let fname = dst_p
                .file_name()
                .and_then(|s| s.to_str())
                .unwrap_or("artifact");
            let backup_file = match fs::symlink_metadata(dst_p) {
                Ok(dst_sym)
                    if !dst_sym.file_type().is_symlink() && dst_sym.file_type().is_file() =>
                {
                    let backup_p =
                        dst_parent.join(format!(".turbo_backup_{}_{}_{}", pid, seq, fname));
                    let (b_hash, b_len) =
                        write_verified_copy_or_link(dst_p, &backup_p, false, true)?;
                    Some((backup_p, b_hash, b_len))
                }
                Ok(dst_sym) if dst_sym.file_type().is_symlink() => {
                    anyhow::bail!(
                        "Refusing to overwrite symlinked destination artifact `{}`",
                        dst_p.display()
                    );
                }
                Ok(_) => None,
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
                Err(e) => return Err(e.into()),
            };
            backups.push(BackupRecord {
                dst_path: dst_p.to_path_buf(),
                backup_file,
            });
            if !should_keep {
                stale_to_remove.push(dst_p.to_path_buf());
                continue;
            }
            match fs::symlink_metadata(src_p) {
                Ok(sym) => {
                    if sym.file_type().is_symlink() || !src_p.starts_with(tmp_dir) {
                        anyhow::bail!(
                            "Refusing to publish symlink or out-of-sandbox artifact `{}`",
                            src_p.display()
                        );
                    }
                    if !sym.file_type().is_file() || sym.len() == 0 {
                        anyhow::bail!(
                            "Refusing to publish non-regular or empty artifact `{}`",
                            src_p.display()
                        );
                    }
                    let stage_p =
                        dst_parent.join(format!(".turbo_stage_{}_{}_{}", pid, seq, fname));
                    let _ = write_verified_copy_or_link(src_p, &stage_p, true, false)?;
                    staged_renames.push((stage_p, dst_p.to_path_buf()));
                }
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                    stale_to_remove.push(dst_p.to_path_buf());
                }
                Err(e) => return Err(e.into()),
            }
        }
        Ok(())
    })();

    if let Err(e) = stage_res {
        for (stage_p, _) in &staged_renames {
            let _ = fs::remove_file(stage_p);
        }
        for rec in &backups {
            if let Some((ref backup_p, _, _)) = rec.backup_file {
                let _ = fs::remove_file(backup_p);
            }
        }
        return Err(e);
    }

    let fmt_rb = |staged_renames: &[(PathBuf, PathBuf)], backups: &[BackupRecord]| -> String {
        rollback_publish_state(node, had_valid_pre_publish_set, staged_renames, backups)
            .err()
            .map(|re| format!("; rollback error: {}", re))
            .unwrap_or_default()
    };

    // Phase 2a: Commit staged files via atomic in-place POSIX rename (`rename` replaces `dst_p` atomically),
    // rolling back and verifying all destinations from `backups` if any rename fails.
    for (stage_p, dst_p) in &staged_renames {
        if let Err(e) = fs::rename(stage_p, dst_p) {
            let sfx = fmt_rb(&staged_renames, &backups);
            return Err(e).with_context(|| {
                format!(
                    "Failed to atomically rename staged artifact `{}` -> `{}`{}",
                    stage_p.display(),
                    dst_p.display(),
                    sfx
                )
            });
        }
    }

    // Phase 2b: Transactionally remove any stale companion artifacts, rolling back if removal fails.
    for stale_p in &stale_to_remove {
        match fs::symlink_metadata(stale_p) {
            Ok(_) => {
                if let Err(e) = fs::remove_file(stale_p) {
                    let sfx = fmt_rb(&staged_renames, &backups);
                    return Err(e).with_context(|| {
                        format!(
                            "Failed to remove stale companion artifact `{}`{}",
                            stale_p.display(),
                            sfx
                        )
                    });
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => {
                let sfx = fmt_rb(&staged_renames, &backups);
                return Err(e).with_context(|| {
                    format!(
                        "Failed to stat stale companion artifact `{}`{}",
                        stale_p.display(),
                        sfx
                    )
                });
            }
        }
    }

    // Phase 3: Re-validate the published destination artifact set before removing backups
    if !validate_materialized_module_artifacts(node, false) {
        let sfx = fmt_rb(&staged_renames, &backups);
        anyhow::bail!(
            "Post-publish artifact set validation failed for module `{}`{}",
            node.module_name,
            sfx
        );
    }

    // Phase 4: Clean up backup files and verify their removal
    for rec in backups {
        if let Some((backup_p, _, _)) = rec.backup_file {
            if let Err(e) = fs::remove_file(&backup_p) {
                if e.kind() != std::io::ErrorKind::NotFound {
                    return Err(e).with_context(|| {
                        format!(
                            "Failed to remove temporary backup file `{}` after commit",
                            backup_p.display()
                        )
                    });
                }
            }
        }
    }
    Ok(())
}

pub(super) fn publish_staged_module_compile_output(
    node: &ModuleNode,
    staged: StagedModuleCompileOutput,
) -> Result<ModuleCompileOutput> {
    let (dur_ms, stdout_str, tmp_guard) = staged;
    let tmp_dir = &tmp_guard.0;
    let rel_slash = module_name_to_rel_slash(&node.module_name);
    let tmp_olean = tmp_dir.join(format!("{}.olean", rel_slash));
    let tmp_ilean = tmp_dir.join(format!("{}.ilean", rel_slash));
    let tmp_c = tmp_dir.join(format!("{}.c", rel_slash));
    let tmp_srv = PathBuf::from(format!("{}.server", tmp_olean.display()));
    let tmp_priv = PathBuf::from(format!("{}.private", tmp_olean.display()));
    let tmp_ir = tmp_olean.with_extension("ir");
    let tmp_ir_sig = PathBuf::from(format!("{}.sig", tmp_ir.display()));
    if super::active_slean_backend_bin()?.is_some() {
        fs::write(tmp_olean.with_extension("turbo_slean_untrusted"), b"1\n")?;
    }
    publish_module_artifacts_atomic(
        tmp_dir,
        node,
        &tmp_olean,
        &tmp_ilean,
        &tmp_srv,
        &tmp_priv,
        &tmp_ir,
        &tmp_ir_sig,
        &tmp_c,
    )?;
    let expected_dig = compute_olean_artifact_set_digest(&node.olean_path)?;
    Ok((dur_ms, stdout_str, expected_dig))
}

pub(super) fn normalize_lexical_path(p: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for comp in p.components() {
        match comp {
            std::path::Component::CurDir => {}
            std::path::Component::ParentDir => {
                if !out.pop() {
                    out.push(comp);
                }
            }
            _ => out.push(comp),
        }
    }
    out
}

/// Whether every cached file output of a module lands on one of `node`'s artifact paths.
pub(super) fn cas_outputs_bound_to_node(outputs: &[BlobEntry], target_root: &Path, node: &ModuleNode) -> bool {
    let expected: Vec<PathBuf> = olean_artifact_paths(&node.olean_path)
        .into_iter()
        .map(|(_, p)| {
            p.canonicalize()
                .unwrap_or_else(|_| normalize_lexical_path(&p))
        })
        .chain([node
            .c_path
            .canonicalize()
            .unwrap_or_else(|_| normalize_lexical_path(&node.c_path))])
        .collect();
    outputs
        .iter()
        .filter(|o| !o.rel_path.starts_with("thm:"))
        .all(|o| {
            let cand = target_root.join(&o.rel_path);
            let norm = cand
                .canonicalize()
                .unwrap_or_else(|_| normalize_lexical_path(&cand));
            expected.contains(&norm)
        })
}

/// W1.5-WARM-C: one bound `(kind, path, size, content hash)` row of a `LocalOnly` published set.
pub(super) type LocalOnlyManifestRow = (String, String, u64, String);

/// W1.5-WARM-C: manifest sidecar (`thm:local_manifest`) binding the complete published output
/// set of a `LocalOnly` module — module, wrapped action key, and per-row (kind, path, size,
/// content hash) — under a blake3 digest over the canonical row encoding, so a restore verifies
/// it is materializing exactly the set that was published. (The manifest row itself is bound by
/// its own content-addressed blob hash.)
#[derive(Debug, Clone, Serialize, Deserialize)]
pub(super) struct LocalOnlyOutputManifest { pub module: String, pub key: String, pub set_digest: String, pub rows: Vec<LocalOnlyManifestRow> }

/// W1.5-WARM-C: canonical blake3 digest binding `(module, key, kind, path, size, content hash)`
/// across the complete output set — rows sorted by `(rel_path, kind)` and encoded as one
/// canonical JSON document (tuples are arrays; no map-key ambiguity), so splicing rows between
/// sets or reordering cannot reproduce a digest.
pub(super) fn local_only_output_set_digest(module: &str, key: &str, rows: &[LocalOnlyManifestRow]) -> String {
    let mut sorted = rows.to_vec();
    sorted.sort_by(|a, b| (&a.1, &a.0).cmp(&(&b.1, &b.0)));
    blake3::hash(&serde_json::to_vec(&(module, key, sorted)).unwrap()).to_hex().to_string()
}

/// W1.5-WARM-C: a published row's `kind` must match its path role — a `.olean` row labeled `c`
/// (or any other swap) refuses the whole `LocalOnly` hit, never silently dropped; a `c` row only
/// exists for a `needs_c` module.
pub(super) fn local_only_kind_matches_path(needs_c: bool, kind: &str, rel_path: &str) -> bool {
    let tail = |suffix: &str| rel_path.ends_with(suffix);
    match kind {
        "olean" => tail(".olean"), "ilean" => tail(".ilean"), "olean_server" => tail(".olean.server"), "olean_private" => tail(".olean.private"),
        "ir" => tail(".ir") && !tail(".ir.sig"), "ir_sig" => tail(".ir.sig"), "c" => needs_c && tail(".c"), _ => false,
    }
}

/// W1.5-WARM-C: complete output-set validation for a `LocalOnly` CAS restore. Succeeds only
/// when every stored row is expected: the `thm:*` sidecars are exactly {`thm:trace_log`,
/// `thm:csimp_posture`, `thm:local_manifest`}, every non-sidecar row's `kind` matches its path
/// role (a forged `.olean` row labeled `c` refuses — never silently dropped), and the
/// `thm:local_manifest` blob content-verifies, binds `(module, key)`, and covers the complete
/// row set under its bound `(module, key, kind, path, size, content hash)` artifact-set digest.
pub(super) fn validate_local_only_output_set(outputs: &[BlobEntry], module: &str, action_key: &str, needs_c: bool, store: &TurboStore) -> Option<()> {
    let mut manifest: Option<&BlobEntry> = None;
    for e in outputs {
        if e.rel_path.starts_with("thm:") {
            match e.rel_path.as_str() {
                "thm:trace_log" | "thm:csimp_posture" => {}
                "thm:local_manifest" if manifest.is_none() => manifest = Some(e),
                _ => return None,
            }
        } else if !local_only_kind_matches_path(needs_c, &e.kind, &e.rel_path) {
            return None;
        }
    }
    let entry = manifest?;
    if entry.kind != "local_manifest" { return None; }
    let bytes = store.read_blob_verified(&entry.blob_hash).ok()?;
    if bytes.len() as u64 != entry.size_bytes { return None; }
    let man: LocalOnlyOutputManifest = serde_json::from_slice(&bytes).ok()?;
    if man.module != module || man.key != action_key { return None; }
    let mut rows = man.rows.clone();
    // The manifest binds every row except itself (its own integrity is its content hash).
    let mut outs: Vec<LocalOnlyManifestRow> = outputs.iter().filter(|e| e.rel_path != "thm:local_manifest")
        .map(|e| (e.kind.clone(), e.rel_path.clone(), e.size_bytes, e.blob_hash.clone())).collect();
    rows.sort();
    outs.sort();
    if rows.len() != outs.len() || rows.iter().zip(outs.iter()).any(|(a, b)| a != b) { return None; }
    (local_only_output_set_digest(&man.module, &man.key, &man.rows) == man.set_digest).then_some(())
}

#[cfg(test)]
#[allow(clippy::too_many_arguments)]
pub(super) fn store_module_artifacts_in_cas(
    store: &mut TurboStore,
    canon_project_dir: &Path,
    node: &ModuleNode,
    mod_action_key: &str,
    toolchain: &str,
    trust_domain: &str,
    pin_level: i64,
    dur_ms: i64,
) -> Result<Vec<BlobEntry>> {
    let base_dir = if node.pkg_root.starts_with(canon_project_dir) {
        canon_project_dir
    } else {
        &node.pkg_root
    };
    let blob_items = {
        let lock = PUBLISH_LOCK.get_or_init(|| Mutex::new(()));
        let _guard = lock
            .lock()
            .map_err(|_| anyhow::anyhow!("Module artifact publication mutex poisoned"))?;
        let preserve_lake = crate::lake_build::worktree_auto_link_disabled(canon_project_dir)
            || package_is_read_only(canon_project_dir, &node.pkg_root);
        let _flock_guard = acquire_publish_flock_mode(&node.pkg_root, false, preserve_lake)?;
        let artifact_files = collect_module_artifact_paths(node);
        let paths: Vec<_> = artifact_files.iter().map(|(_, p)| p.clone()).collect();
        _flock_guard.read_consistent(&paths, || {
            let mut items = Vec::with_capacity(artifact_files.len() + 1);
            for (kind, abs_path) in artifact_files {
                let bytes = fs::read(&abs_path)?;
                let hash = blake3::hash(&bytes).to_hex().to_string();
                let sz = bytes.len() as u64;
                let rel_path = abs_path
                    .strip_prefix(base_dir)
                    .unwrap_or(&abs_path)
                    .to_string_lossy()
                    .replace('\\', "/");
                items.push((hash, bytes, kind.to_string(), rel_path, sz));
            }
            let existing_log = read_existing_trace_log(node);
            if !existing_log.is_empty() {
                let bytes = serde_json::to_vec(&existing_log)?;
                let hash = blake3::hash(&bytes).to_hex().to_string();
                let sz = bytes.len() as u64;
                items.push((
                    hash,
                    bytes,
                    "trace_log".to_string(),
                    "thm:trace_log".to_string(),
                    sz,
                ));
            }
            Ok(items)
        })?
    };
    commit_staged_module_cas_entry(
        store,
        mod_action_key,
        toolchain,
        trust_domain,
        pin_level,
        dur_ms,
        blob_items,
    )
}

/// Orchestrate native Lean module compilation across the resolved DAG without invoking `lake build`.
/// Uses per-module CAS (`module_unit`), bounded worker parallelism (`jobs`), temporary output
/// directories, and atomic publication.
#[cfg(test)]
#[derive(Debug, Clone)]
pub(crate) struct NativeSchedulerTestEvent {
    pub kind: String,
    pub modules: Vec<String>,
    pub at_ns: u64,
}

#[cfg(test)]
pub(super) type NativeSchedulerTestHook = dyn Fn(&str, &[String]) + Send + Sync;

#[cfg(test)]
pub(super) static TEST_NATIVE_SCHEDULER_EVENTS: OnceLock<Mutex<Option<Vec<NativeSchedulerTestEvent>>>> =
    OnceLock::new();

#[cfg(test)]
pub(super) static TEST_NATIVE_SCHEDULER_HOOK: OnceLock<
    Mutex<Option<std::sync::Arc<NativeSchedulerTestHook>>>,
> = OnceLock::new();

#[cfg(test)]
pub(super) static TEST_NATIVE_SCHEDULER_EPOCH: OnceLock<Instant> = OnceLock::new();

pub(super) fn record_scheduler_test_event(kind: &str, modules: &[String]) {
    #[cfg(test)]
    {
        let hook_opt = TEST_NATIVE_SCHEDULER_HOOK
            .get()
            .and_then(|l| l.lock().ok().and_then(|g| g.clone()));
        if let Some(hook) = hook_opt {
            hook(kind, modules);
        }
        let epoch = *TEST_NATIVE_SCHEDULER_EPOCH.get_or_init(Instant::now);
        let at_ns = epoch.elapsed().as_nanos() as u64;
        if let Some(lock) = TEST_NATIVE_SCHEDULER_EVENTS.get() {
            if let Ok(mut guard) = lock.lock() {
                if let Some(ref mut vec) = *guard {
                    vec.push(NativeSchedulerTestEvent {
                        kind: kind.to_string(),
                        modules: modules.to_vec(),
                        at_ns,
                    });
                }
            }
        }
    }
    #[cfg(not(test))]
    {
        let _ = (kind, modules);
    }
}

pub(super) fn compute_dag_schedule_edges(
    nodes: &BTreeMap<String, ModuleNode>,
    shared_libs: &[SharedLibSpec],
) -> (BTreeMap<String, usize>, BTreeMap<String, Vec<String>>) {
    let mut shared_local_map: HashMap<(PathBuf, String), Vec<String>> = HashMap::new();
    for s in shared_libs {
        shared_local_map.insert(
            (s.pkg_root.clone(), s.lib_name.clone()),
            s.local_modules.clone(),
        );
    }
    let mut in_degree: BTreeMap<String, usize> = BTreeMap::new();
    let mut dependents: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (m, node) in nodes {
        let deg = node
            .direct_dag_deps
            .iter()
            .filter(|d| nodes.contains_key(*d))
            .count();
        in_degree.insert(m.clone(), deg);
        for d in &node.direct_dag_deps {
            if nodes.contains_key(d) {
                dependents.entry(d.clone()).or_default().push(m.clone());
            }
        }
    }
    for list in dependents.values_mut() {
        list.sort();
        list.dedup();
    }
    if !shared_local_map.is_empty() {
        for m in nodes.keys().cloned().collect::<Vec<_>>() {
            let Some(node) = nodes.get(&m) else {
                continue;
            };
            let node_in_shared = shared_libs
                .iter()
                .any(|s| s.local_modules.iter().any(|lm| lm == &m));
            let mut visited_t: HashSet<String> = HashSet::new();
            let mut stack_t: Vec<String> = node.direct_dag_deps.clone();
            while let Some(dep_mod) = stack_t.pop() {
                if !visited_t.insert(dep_mod.clone()) {
                    continue;
                }
                let Some(dn) = nodes.get(&dep_mod) else {
                    continue;
                };
                stack_t.extend(dn.direct_dag_deps.iter().cloned());
                if !node.is_exe_target && !dn.is_exe_target && dn.target_name == node.target_name {
                    continue;
                }
                let is_direct_dep = node.direct_dag_deps.iter().any(|d| d == &dep_mod);
                if !(node.precompile_modules
                    || dn.precompile_modules
                    || node_in_shared
                    || (node.needs_dynlib && is_direct_dep))
                    || dn.is_exe_target
                {
                    continue;
                }
                let Some(locals) =
                    shared_local_map.get(&(dn.pkg_root.clone(), dn.target_name.clone()))
                else {
                    continue;
                };
                for local in locals {
                    if local == &m || !nodes.contains_key(local) {
                        continue;
                    }
                    let already = dependents
                        .get(local)
                        .is_some_and(|list| list.iter().any(|c| c == &m));
                    if !already {
                        *in_degree.entry(m.clone()).or_insert(0) += 1;
                        dependents.entry(local.clone()).or_default().push(m.clone());
                    }
                }
            }
        }
        for list in dependents.values_mut() {
            list.sort();
            list.dedup();
        }
    }
    (in_degree, dependents)
}

pub(super) type ModuleDepAndDynlibDigests = (Vec<(String, String)>, Vec<PathBuf>, Vec<(String, String)>);

type DepVisOleanVal = (Vec<ParsedImport>, bool);
type DepVisOleanKey = (PathBuf, u64, u64, u64, i64, i64, i64, i64);

thread_local! {
    static DEP_VIS_OLEAN_MEMO: std::cell::RefCell<Option<HashMap<DepVisOleanKey, DepVisOleanVal>>> =
        const { std::cell::RefCell::new(None) };
}

struct DepVisSpecMemoGuard(
    Option<HashMap<DepVisOleanKey, DepVisOleanVal>>,
    std::marker::PhantomData<*const ()>,
);
impl DepVisSpecMemoGuard {
    fn enter() -> Self {
        let prev = DEP_VIS_OLEAN_MEMO.with(|c| c.borrow_mut().replace(HashMap::new()));
        Self(prev, std::marker::PhantomData)
    }
}
impl Drop for DepVisSpecMemoGuard {
    fn drop(&mut self) {
        let prev = self.0.take();
        DEP_VIS_OLEAN_MEMO.with(|c| *c.borrow_mut() = prev);
    }
}

/// Open `op` without following the final symlink (`O_NOFOLLOW`), derive metadata from the opened
/// fd, read/parse `.olean` binary imports through that same fd, and verify fd metadata + pathname
/// `(dev, ino)` remained stable before admitting to the per-build memo. Respects
/// `LOCAL_POLICY_HASH_MEMO_BYPASS` so authoritative post-lock revalidation always reads fresh.
fn parse_olean_binary_imports_memoized(op: &Path) -> Option<DepVisOleanVal> {
    use std::io::Read;
    let bypass = LOCAL_POLICY_HASH_MEMO_BYPASS.with(|c| c.get());
    let memo_active = !bypass && DEP_VIS_OLEAN_MEMO.with(|c| c.borrow().is_some());
    if !memo_active {
        return fs::read(op).ok().and_then(|bytes| parse_olean_binary_imports(&bytes));
    }
    let mut opts = fs::OpenOptions::new();
    opts.read(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.custom_flags(libc::O_NOFOLLOW);
    }
    let Ok(mut f) = opts.open(op) else {
        // Preserve symlink fallback without memoizing when final component is a symlink.
        return fs::read(op).ok().and_then(|bytes| parse_olean_binary_imports(&bytes));
    };
    let md = f.metadata().ok()?;
    if !md.is_file() {
        return None;
    }
    #[cfg(unix)]
    let key_opt = {
        use std::os::unix::fs::MetadataExt;
        let sig = crate::zygote::OleanFileStatSig::from_meta(&md);
        let eligible = crate::zygote::dev_records_subsecond_timestamps(&sig)
            && olean_stat_sig_trusted_at(&sig, crate::zygote::wall_clock_ns())
            && crate::shm_cache::path_is_on_local_fs(op);
        eligible.then(|| (op.to_path_buf(), md.dev(), md.ino(), md.len(), md.mtime(), md.mtime_nsec(), md.ctime(), md.ctime_nsec()))
    };
    #[cfg(not(unix))]
    let key_opt: Option<DepVisOleanKey> = None;
    if let Some(ref k) = key_opt {
        if let Some(hit) = DEP_VIS_OLEAN_MEMO.with(|c| c.borrow().as_ref().and_then(|m| m.get(k).cloned())) {
            return Some(hit);
        }
    }
    let mut bytes = Vec::new();
    let len = usize::try_from(md.len()).ok()?;
    bytes.try_reserve_exact(len).ok()?;
    f.read_to_end(&mut bytes).ok()?;
    let parsed = parse_olean_binary_imports(&bytes)?;
    #[cfg(unix)]
    if let Some(k) = key_opt {
        use std::os::unix::fs::MetadataExt;
        let post_fd = f.metadata().ok();
        let post_path = fs::symlink_metadata(op).ok();
        let stable = post_fd.is_some_and(|m| {
            m.dev() == k.1 && m.ino() == k.2 && m.len() == k.3 && m.len() == bytes.len() as u64
                && m.mtime() == k.4 && m.mtime_nsec() == k.5 && m.ctime() == k.6 && m.ctime_nsec() == k.7
        }) && post_path.is_some_and(|m| m.is_file() && m.dev() == k.1 && m.ino() == k.2);
        if stable {
            DEP_VIS_OLEAN_MEMO.with(|c| {
                if let Some(m) = c.borrow_mut().as_mut() {
                    m.insert(k, parsed.clone());
                }
            });
        }
    }
    Some(parsed)
}

pub(super) fn resolve_dep_module_visibility_spec(
    cfg: &ProjectConfig,
    dag: &ModuleDag,
    node: &ModuleNode,
    mod_name: &str,
) -> (bool, Option<Vec<ParsedImport>>) {
    if let Some(dn) = dag.nodes.get(mod_name) {
        return (dn.is_module, Some(dn.import_specs.clone()));
    }
    let src_opt = resolve_importable_module_in_package(&cfg.root_pkg, true, mod_name)
        .or_else(|| {
            cfg.dep_pkgs
                .iter()
                .find_map(|dp| resolve_importable_module_in_package(dp, false, mod_name))
        })
        .map(|sp| sp.src_path);
    if let Some(sp) = src_opt.filter(|p| p.is_file()) {
        if let Ok(an) = load_source_analysis_cached(&sp) {
            return (an.header.is_module, Some(an.header.import_specs.clone()));
        }
        if let Ok(raw) = fs::read_to_string(&sp) {
            let hdr = parse_header_info(&raw);
            return (hdr.is_module, Some(hdr.import_specs));
        }
    }
    let olean_opt = node
        .external_olean_deps
        .iter()
        .find(|(em, _)| em == mod_name)
        .map(|(_, p)| p.clone())
        .or_else(|| {
            resolve_importable_module_in_package(&cfg.root_pkg, true, mod_name)
                .or_else(|| {
                    cfg.dep_pkgs
                        .iter()
                        .find_map(|dp| resolve_importable_module_in_package(dp, false, mod_name))
                })
                .map(|sp| {
                    sp.build_lib_lean_dir
                        .join(format!("{}.olean", module_name_to_rel_slash(mod_name)))
                })
        });
    if let Some((specs, is_mod)) = olean_opt
        .as_ref()
        .and_then(|op| parse_olean_binary_imports_memoized(op))
    {
        return (is_mod, Some(specs));
    }
    if !cfg.toolchain_lib_lean.as_os_str().is_empty() {
        let toolchain_olean = cfg
            .toolchain_lib_lean
            .join(format!("{}.olean", module_name_to_rel_slash(mod_name)));
        if toolchain_olean.is_file() {
            let tc_is_mod =
                PathBuf::from(format!("{}.server", toolchain_olean.display())).is_file();
            return (tc_is_mod, Some(Vec::new()));
        }
    }
    let is_mod = olean_opt
        .as_ref()
        .is_some_and(|op| PathBuf::from(format!("{}.server", op.display())).is_file());
    (is_mod, None)
}

pub(crate) fn compute_node_dep_visibility_map(
    cfg: &ProjectConfig,
    dag: &ModuleDag,
    node: &ModuleNode,
) -> (HashMap<String, DepImportVisibility>, HashMap<String, bool>) {
    let mut vis_map: HashMap<String, DepImportVisibility> = HashMap::new();
    let mut is_mod_map: HashMap<String, bool> = HashMap::new();
    let mut specs_cache: HashMap<String, (bool, Option<Vec<ParsedImport>>)> = HashMap::new();
    let mut get_info = |m: &str| -> (bool, Option<Vec<ParsedImport>>) {
        if let Some(cached) = specs_cache.get(m) {
            return cached.clone();
        }
        let info = resolve_dep_module_visibility_spec(cfg, dag, node, m);
        specs_cache.insert(m.to_string(), info.clone());
        info
    };

    if !node.is_module {
        for dep in &node.expected_all_deps {
            let (is_mod, _) = get_info(dep);
            is_mod_map.insert(dep.clone(), is_mod);
            vis_map.insert(dep.clone(), DepImportVisibility::All);
        }
        return (vis_map, is_mod_map);
    }

    let mut raise_vis = |m: &str, v: DepImportVisibility| -> bool {
        let prev = vis_map.get(m).copied();
        if prev.is_none_or(|p| v > p) {
            vis_map.insert(m.to_string(), v);
            true
        } else {
            false
        }
    };

    // Walk stack carries `(module, import_all, needs_meta)`, matching `build_setup_json`.
    let mut walk_stack: Vec<(String, bool, bool)> = Vec::new();
    for imp in &node.import_specs {
        if imp.module == node.module_name {
            continue;
        }
        let (is_mod, _) = get_info(&imp.module);
        is_mod_map.insert(imp.module.clone(), is_mod);
        let direct_vis = if !is_mod || imp.import_all {
            DepImportVisibility::All
        } else if imp.is_meta {
            DepImportVisibility::MetaExport
        } else {
            DepImportVisibility::PublicExport
        };
        raise_vis(&imp.module, direct_vis);
    }
    for imp in node.import_specs.iter().rev() {
        if imp.module == node.module_name {
            continue;
        }
        let (imp_is_mod, sub_specs_opt) = get_info(&imp.module);
        let Some(sub_specs) = sub_specs_opt else {
            // Fail closed: if transitive specs cannot be resolved, mark all remaining deps `All`.
            for dep in &node.expected_all_deps {
                let (dm, _) = get_info(dep);
                is_mod_map.insert(dep.clone(), dm);
                vis_map.insert(dep.clone(), DepImportVisibility::All);
            }
            return (vis_map, is_mod_map);
        };
        let imp_all = !imp_is_mod || imp.import_all;
        for sub in sub_specs.iter().rev() {
            if sub.module == imp.module {
                continue;
            }
            let reachable = imp_all || sub.is_exported;
            let c_all = imp_all && sub.import_all;
            let c_meta = imp.is_meta || (reachable && sub.is_meta);
            if reachable || c_meta {
                walk_stack.push((sub.module.clone(), c_all, c_meta));
            }
        }
    }

    while let Some((cur, import_all, needs_meta)) = walk_stack.pop() {
        let (is_mod, sub_specs_opt) = get_info(&cur);
        is_mod_map.insert(cur.clone(), is_mod);
        let eff_all = !is_mod || import_all;
        let target_vis = if eff_all {
            DepImportVisibility::All
        } else if needs_meta {
            DepImportVisibility::MetaExport
        } else {
            DepImportVisibility::PublicExport
        };
        if !raise_vis(&cur, target_vis) {
            continue;
        }
        let Some(sub_specs) = sub_specs_opt else {
            for dep in &node.expected_all_deps {
                let (dm, _) = get_info(dep);
                is_mod_map.insert(dep.clone(), dm);
                vis_map.insert(dep.clone(), DepImportVisibility::All);
            }
            return (vis_map, is_mod_map);
        };
        for sub in sub_specs.iter().rev() {
            if sub.module == cur {
                continue;
            }
            let reachable = eff_all || sub.is_exported;
            let child_import_all = eff_all && sub.import_all;
            let child_needs_meta = needs_meta || (reachable && sub.is_meta);
            if reachable || child_needs_meta {
                walk_stack.push((sub.module.clone(), child_import_all, child_needs_meta));
            }
        }
    }

    for dep in &node.expected_all_deps {
        let (is_mod, _) = get_info(dep);
        is_mod_map.entry(dep.clone()).or_insert(is_mod);
        vis_map
            .entry(dep.clone())
            .or_insert(DepImportVisibility::PublicExport);
    }
    (vis_map, is_mod_map)
}

pub(super) fn gather_module_dep_digests_and_dynlibs(
    cfg: &ProjectConfig,
    dag: &ModuleDag,
    node: &ModuleNode,
    tier_digests: &HashMap<String, ModuleArtifactTierDigests>,
) -> Result<ModuleDepAndDynlibDigests> {
    let (vis_map, is_mod_map) = compute_node_dep_visibility_map(cfg, dag, node);
    let select_dig = |m: &str, tiers: &ModuleArtifactTierDigests| -> String {
        let vis = vis_map.get(m).copied().unwrap_or(DepImportVisibility::All);
        let dep_is_mod = is_mod_map.get(m).copied().unwrap_or(false);
        tiers.for_visibility(vis, node.is_module && dep_is_mod)
    };
    let mut dep_digests_map: BTreeMap<String, String> = BTreeMap::new();
    let mut dep_work: VecDeque<&str> = VecDeque::new();
    for d in &node.direct_dag_deps {
        dep_work.push_back(d);
    }
    for (ext_m, _) in &node.external_olean_deps {
        if let Some(tiers) = tier_digests.get(ext_m) {
            dep_digests_map.insert(ext_m.clone(), select_dig(ext_m, tiers));
        }
    }
    while let Some(cur_dep) = dep_work.pop_front() {
        if dep_digests_map.contains_key(cur_dep) {
            continue;
        }
        let tiers = tier_digests.get(cur_dep).ok_or_else(|| {
            anyhow::anyhow!(
                "Internal DAG error: dependency `{}` of `{}` missing olean digest",
                cur_dep,
                node.module_name
            )
        })?;
        dep_digests_map.insert(cur_dep.to_string(), select_dig(cur_dep, tiers));
        if let Some(dep_node) = dag.nodes.get(cur_dep) {
            for sub_d in &dep_node.direct_dag_deps {
                if !dep_digests_map.contains_key(sub_d) {
                    dep_work.push_back(sub_d);
                }
            }
            for (ext_m, _) in &dep_node.external_olean_deps {
                if let Some(etiers) = tier_digests.get(ext_m) {
                    dep_digests_map
                        .entry(ext_m.clone())
                        .or_insert_with(|| select_dig(ext_m, etiers));
                }
            }
        }
    }
    let dep_digests_vec: Vec<(String, String)> = dep_digests_map.into_iter().collect();
    let raw_imp_dynlibs = compute_module_raw_import_dynlibs(dag, node);
    let mut dynlib_digests: Vec<(String, String)> = Vec::with_capacity(raw_imp_dynlibs.len());
    for dp in &raw_imp_dynlibs {
        let bytes = fs::read(dp).with_context(|| {
            format!(
                "Failed to read imported precompiled shared library `{}` for `{}`",
                dp.display(),
                node.module_name
            )
        })?;
        let tag = dp
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or("dynlib")
            .to_string();
        dynlib_digests.push((tag, blake3::hash(&bytes).to_hex().to_string()));
    }
    Ok((dep_digests_vec, raw_imp_dynlibs, dynlib_digests))
}

/// Compute the canonical transitive ancestor `@[csimp]` posture digest for `node` across
/// both DAG dependencies and external `.olean` dependencies (including transitive external
/// imports recorded in `active_obs`), plus per-dependency observation coverage: the bool is
/// `true` iff every reachable dependency has an entry in `active_obs` (vacuously `true` for a
/// dependency-free module), so "observed empty" is never claimed from a global snapshot that
/// merely observed some *other* module. Returns digest `None` when no reachable ancestor carries
/// any `@[csimp]` / `@[scoped csimp]` entries.
pub(super) fn compute_dep_csimp_posture_for_node(
    dag: &ModuleDag,
    node: &ModuleNode,
    active_obs: &BTreeMap<String, crate::kernel::CompiledModuleCsimpObservation>,
) -> (Option<String>, bool) {
    let mut stack: Vec<&str> = node.direct_dag_deps.iter().map(String::as_str).collect();
    for (ext_m, _) in &node.external_olean_deps {
        stack.push(ext_m.as_str());
    }
    let mut visited: HashSet<&str> = HashSet::new();
    let mut ancestor_map: BTreeMap<String, Vec<crate::kernel::CompiledCsimpObservation>> =
        BTreeMap::new();
    let mut any_non_empty = false;
    let mut fully_observed = true;
    while let Some(d) = stack.pop() {
        if !visited.insert(d) {
            continue;
        }
        if let Some(obs) = active_obs.get(d) {
            if !obs.entries.is_empty() {
                any_non_empty = true;
            }
            ancestor_map.insert(d.to_string(), obs.entries.clone());
            for imp in &obs.imports {
                if !visited.contains(imp.as_str()) {
                    stack.push(imp.as_str());
                }
            }
        } else {
            fully_observed = false;
        }
        if let Some(dn) = dag.nodes.get(d) {
            for dd in &dn.direct_dag_deps {
                if !visited.contains(dd.as_str()) {
                    stack.push(dd.as_str());
                }
            }
            for (ext_m, _) in &dn.external_olean_deps {
                if !visited.contains(ext_m.as_str()) {
                    stack.push(ext_m.as_str());
                }
            }
        }
    }
    let digest = if any_non_empty {
        Some(crate::kernel::compute_transitive_csimp_posture_digest(
            &node.module_name,
            &ancestor_map,
        ))
    } else {
        None
    };
    (digest, fully_observed)
}

// ---- W1.5-WARM-B: `local-policy-v1` identity collection for `CacheEligibility::LocalOnly`. ----
// Default deny: in WARM-B the collected identity only feeds the census-observable wrapped key;
// WARM-C will gate actual local reuse on it. Every mandatory component is collected from resolved
// project state, and any unavailable component refuses (`None`) — never a synthetic observation.

/// Collect the complete mandatory `local-policy-v1` identity inputs for one `LocalOnly` module.
/// `None` refuses (no wrapped key exists): any mandatory component is missing, unreadable, or the
/// source bytes changed after the DAG keyed them. The posture evidence class (`posture_state`) is
/// bound verbatim — observed closures hash as `2`/`1`, and a dump-unobserved fast-local closure
/// hashes as `0` with every dep's artifact bytes content-bound in the wrapped key.
#[allow(clippy::too_many_arguments)]
pub(super) fn try_collect_local_policy_identity(
    cfg: &ProjectConfig, dag: &ModuleDag, node: &ModuleNode, domain: &str, reason_mask: u64,
    lean_path_env: &str, ld_library_path_env: &str, dep_digests: &[(String, String)],
    dep_csimp_posture: Option<&str>, posture_observed: bool,
) -> Option<LocalPolicyIdentity> {
    // Posture evidence: 2 = observed non-empty closure, 1 = observed empty, 0 = unavailable.
    // Observed empty ≠ unavailable, and coverage is per-dependency (DAG and external `.olean`
    // edges alike). W1.5-WARM-C + V3-LOCAL-POLICY-CLEAN: state `0` binds every loaded artifact
    // byte of each dependency (for `module`-mode importers under `PublicExport`/`MetaExport`, Lean
    // loads only `.olean` + `.ir` + `.ir.sig` and never `.olean.private`/`.olean.server`/`.ilean`,
    // while `All` and non-module imports bind the complete companion set) plus loaded
    // extension-bearing plugins and loader/toolchain identity; partial observation stays state `0`.
    let posture_state = if !posture_observed { 0u8 } else if dep_csimp_posture.is_some() { 2u8 } else { 1u8 };
    let mut resolved: Vec<(&'static [u8], Vec<u8>)> = lean_path_env.split(':').map(|d| (&b"lean_path_entry"[..], d.as_bytes().to_vec())).collect();
    match std::env::var_os("LEAN_SRC_PATH") { Some(v) => resolved.push((b"lean_src_path", v.to_string_lossy().into_owned().into_bytes())), None => resolved.push((b"lean_src_path_absent", Vec::new())) }
    resolved.push((b"sysroot", local_policy_path_bytes(&canonicalize_dir_cached(&cfg.toolchain_lib)?)));
    for pkg in std::iter::once(&cfg.root_pkg).chain(&cfg.dep_pkgs) { resolved.push((b"package_root", local_policy_path_bytes(&pkg.pkg_root))); }
    resolved.push((b"working_dir", local_policy_path_bytes(&node.pkg_root)));
    resolved.push((b"toolchain_runtime_lib", local_policy_path_bytes(&cfg.toolchain_lib_lean)));
    resolved.push((b"manifest_config", cfg.canonical_config_digest.as_bytes().to_vec())); resolved.push((b"toolchain", cfg.toolchain.as_bytes().to_vec())); resolved.push((b"target", node.target_name.as_bytes().to_vec()));
    let setup_bytes = serde_json::to_vec(&build_setup_json(cfg, dag, node, None, None).ok()?).ok()?;
    // The ordered argv actually spawned, minus its per-run staging paths (weak then strong args,
    // then the fixed `--json` posture flags the compile command appends).
    let response_bytes = node.weak_args.iter().chain(node.strong_args.iter()).map(|a| verification_lake_arg(a).as_bytes().to_vec())
        .chain([b"--json".to_vec(), b"-Dwarn.sorry=true".to_vec(), b"-Ddebug.skipKernelTC=false".to_vec()]).collect::<Vec<Vec<u8>>>().join(&0u8);
    let (dynlibs, load_plugins) = compute_module_setup_load_order(dag, node).ok()?;
    let plugins = dynlibs.into_iter().chain(load_plugins)
        .map(|p| fs::read(&p).ok().map(|content| (local_policy_path_bytes(&p), *blake3::hash(&content).as_bytes()))).collect::<Option<Vec<_>>>()?;
    let child_env = local_policy_child_env(&cfg.lean_bin, lean_path_env, ld_library_path_env);
    let (vis_map, _) = compute_node_dep_visibility_map(cfg, dag, node);
    let mut imports = Vec::new();
    // DAG deps carry their node's `is_module` (the writer emits `.olean.server`/`.olean.private`
    // exactly for module headers); external `.olean` deps have no node and stay `None`.
    let dag_dep_iter = node.direct_dag_deps.iter().filter_map(|d| dag.nodes.get(d).map(|n| (d, n.olean_path.clone(), Some(n.is_module))));
    let ext_dep_iter = node.external_olean_deps.iter().map(|(m, p)| (m, p.clone(), None));
    for (dep, origin, dep_is_module) in dag_dep_iter.chain(ext_dep_iter) {
        let recursive_inputs = dep_digests.iter().find(|(m, _)| m == dep)?.1.clone();
        let vis = vis_map.get(dep.as_str()).copied().unwrap_or(DepImportVisibility::All);
        let artifact_set_digest = local_policy_import_set_digest_presence_bound(&origin, dep_is_module, vis, node.is_module)?;
        imports.push(LocalPolicyImport { name: dep.clone(), origin: local_policy_path_bytes(&origin), artifact_set_digest, recursive_inputs });
    }
    let src = fs::read(&node.src_path).ok()?;
    if blake3::hash(&src).to_hex().as_str() != node.src_blake3 { return None; } // Changed bytes.
    let mut declared_reads = vec![LocalPolicyDeclaredRead { canonical_path: local_policy_path_bytes(&fs::canonicalize(&node.src_path).ok()?),
        is_dir: false, size: src.len() as u64, content_digest: blake3::hash(&src).as_bytes().to_vec() }];
    if let Some(pkg) = super::dag::package_by_root(cfg, &node.pkg_root) {
        let needed: std::collections::BTreeSet<&str> = pkg.libs.iter().filter(|l| lib_can_build_module(l, &node.module_name))
            .flat_map(|l| l.needs.iter().map(String::as_str)).chain(pkg.exes.iter().filter(|e| e.root == node.module_name).flat_map(|e| e.needs.iter().map(String::as_str))).collect();
        for i in &pkg.inputs {
            if !needed.contains(i.name.as_str()) { continue; }
            let digest = if i.is_dir { crate::lake_build::local_policy_dir_read_digest(&i.path)?.into_bytes() } else { blake3::hash(&fs::read(&i.path).ok()?).as_bytes().to_vec() };
            declared_reads.push(LocalPolicyDeclaredRead { canonical_path: local_policy_path_bytes(&i.path), is_dir: i.is_dir, size: i.path.metadata().ok()?.len(), content_digest: digest });
        }
    }
    Some(LocalPolicyIdentity { domain: domain.to_string(), reason_mask,
        policy_identity: crate::splitter::current_policy_identity_with_posture(dep_csimp_posture), posture_state,
        resolved_inputs: resolved, setup_bytes, response_bytes, plugins, child_env, imports, declared_reads,
    })
}

/// W1.5-WARM-C: presence-bound import artifact-set digest for the `local-policy-v1` identity.
/// [`crate::lake_build::local_policy_import_artifact_set_digest`] fails closed on partial
/// companion sets — right for kernel-audit builds, which always emit the full set — but a
/// fast-local `needs_c == false` compile legitimately produces only `.olean` + `.ilean`, which
/// would refuse every importer forever. Complete sets keep the strict WARM-B digest; partial
/// sets bind a presence flag plus (len, digest) per companion slot (the `.olean` itself must
/// still exist): a companion appearing, vanishing, or mutating bytes still rotates the key.
///
/// Fail-closed refusals (`None`): the `.olean` must be a present regular file; every `.olean`/
/// companion that *exists* must be a regular file (`fs::symlink_metadata` — a symlink or
/// directory refuses, never read through); any non-[`std::io::ErrorKind::NotFound`] I/O error
/// refuses; `.ilean` is always required; and a dep that compiles as a `module` (`dep_is_module`,
/// from `dep_node.is_module`) additionally requires its `.olean.server`/`.olean.private`
/// companions. An external dep of unknown provenance with a torn module set (exactly one of the
/// two module companions present) refuses rather than binding a half-written set.
type LocalPolicyStatKey = (PathBuf, crate::zygote::OleanFileStatSig);

thread_local! {
    static LOCAL_POLICY_HASH_MEMO: std::cell::RefCell<Option<HashMap<LocalPolicyStatKey, (u64, [u8; 32])>>> = const { std::cell::RefCell::new(None) };
    static LOCAL_POLICY_HASH_MEMO_BYPASS: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

struct LocalPolicyHashMemoGuard(Option<HashMap<LocalPolicyStatKey, (u64, [u8; 32])>>);
impl LocalPolicyHashMemoGuard {
    fn enter() -> Self {
        let prev = LOCAL_POLICY_HASH_MEMO.with(|c| c.borrow_mut().replace(HashMap::new()));
        Self(prev)
    }
}
impl Drop for LocalPolicyHashMemoGuard {
    fn drop(&mut self) {
        let prev = self.0.take();
        LOCAL_POLICY_HASH_MEMO.with(|c| *c.borrow_mut() = prev);
    }
}

struct LocalPolicyHashMemoBypassGuard(bool);
impl LocalPolicyHashMemoBypassGuard {
    fn enter() -> Self {
        let prev = LOCAL_POLICY_HASH_MEMO_BYPASS.with(|c| c.replace(true));
        Self(prev)
    }
}
impl Drop for LocalPolicyHashMemoBypassGuard {
    fn drop(&mut self) {
        LOCAL_POLICY_HASH_MEMO_BYPASS.with(|c| c.set(self.0));
    }
}

#[cfg(test)]
#[test]
fn local_policy_hash_follows_same_size_edits_within_one_clock_tick() {
    let _memo = LocalPolicyHashMemoGuard::enter();
    let dir = crate::zygote::digest_test_hooks::ClockTestDir::new();
    let file = dir.0.join("X.olean");
    crate::zygote::digest_test_hooks::assert_same_tick_edits_seen(&file, || local_policy_hash_regular_file(&file).unwrap().1, |c| *blake3::hash(c).as_bytes());
}

/// Open without following the final symlink (`O_NOFOLLOW`), derive metadata from the opened fd,
/// read/hash through that same fd, and verify the fd's metadata remained stable before inserting
/// into the per-build memo. Authoritative post-lock revalidation enters
/// [`LocalPolicyHashMemoBypassGuard`] to always perform an independent read.
fn local_policy_hash_regular_file(p: &Path) -> Result<(u64, [u8; 32]), std::io::Error> {
    use std::io::Read;
    let bypass = LOCAL_POLICY_HASH_MEMO_BYPASS.with(|c| c.get());
    let mut opts = fs::OpenOptions::new();
    opts.read(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.custom_flags(libc::O_NOFOLLOW);
    }
    let mut f = opts.open(p)?;
    let observed_ns = crate::zygote::wall_clock_ns();
    let md = f.metadata()?;
    if !md.is_file() {
        return Err(std::io::Error::new(std::io::ErrorKind::InvalidInput, "not a regular file"));
    }
    let sig = crate::zygote::OleanFileStatSig::from_meta(&md);
    let key_opt = (!bypass && super::olean_stat_sig_trusted_at(&sig, observed_ns)).then(|| (p.to_path_buf(), sig));
    if let Some(ref k) = key_opt {
        if let Some(hit) = LOCAL_POLICY_HASH_MEMO.with(|c| c.borrow().as_ref().and_then(|m| m.get(k).copied())) {
            return Ok(hit);
        }
    }
    let mut bytes = Vec::with_capacity(md.len() as usize);
    f.read_to_end(&mut bytes)?;
    let val = (bytes.len() as u64, *blake3::hash(&bytes).as_bytes());
    if let Some(k) = key_opt {
        // Only memoize if the opened fd's metadata remained stable across the read and the
        // pathname still names that file (rejecting concurrent in-place edits or replacements).
        let stable = [f.metadata(), fs::symlink_metadata(p)].iter()
            .all(|m| m.as_ref().is_ok_and(|m| crate::zygote::OleanFileStatSig::from_meta(m) == sig));
        if stable {
            LOCAL_POLICY_HASH_MEMO.with(|c| {
                if let Some(m) = c.borrow_mut().as_mut() { m.insert(k, val); }
            });
        }
    }
    Ok(val)
}

pub(super) fn local_policy_import_set_digest_presence_bound(
    olean_path: &Path, dep_is_module: Option<bool>, vis: DepImportVisibility, importer_is_module: bool,
) -> Option<String> {
    let comp_paths = crate::lake_build::single_olean_companion_paths(olean_path);
    for p in std::iter::once(olean_path).chain(comp_paths.iter().map(|p| p.as_path())) {
        if let Ok(md) = fs::symlink_metadata(p) { if !md.is_file() { return None; } }
    }
    let vis_tag: Option<u8> = if importer_is_module && dep_is_module == Some(true) {
        match vis {
            DepImportVisibility::PublicExport => Some(1),
            DepImportVisibility::MetaExport => Some(2),
            DepImportVisibility::All => None,
        }
    } else {
        None
    };
    if let Some(vtag) = vis_tag {
        // Verify required module companions exist as regular files (fail closed on torn module
        // sets), while hashing only the public-export / meta-export surface (`.olean` + `.ir` +
        // `.ir.sig`), matching `ModuleArtifactTierDigests::for_visibility` so proof-body edits in
        // `.olean.private` do not invalidate downstream `LocalOnly` public/meta importers.
        for req in [&comp_paths[0], &comp_paths[1], &comp_paths[2]] {
            if !fs::symlink_metadata(req).is_ok_and(|m| m.is_file()) { return None; }
        }
        let (olen, oh) = local_policy_hash_regular_file(olean_path).ok()?;
        let mut h = blake3::Hasher::new();
        h.update(b"local-import-set-vis-v2"); h.update(&[vtag]);
        h.update(&olen.to_le_bytes()); h.update(&oh);
        for p in [&comp_paths[3], &comp_paths[4]] {
            match local_policy_hash_regular_file(p) {
                Ok((len, dig)) => { h.update(&[1u8]); h.update(&len.to_le_bytes()); h.update(&dig); }
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => { h.update(&[0u8]); }
                Err(_) => return None,
            }
        }
        return Some(format!("vis{vtag}:{}", h.finalize().to_hex()));
    }
    if let Some(dig) = crate::lake_build::local_policy_import_artifact_set_digest(olean_path) { return Some(format!("full:{dig}")); }
    let (olen, oh) = local_policy_hash_regular_file(olean_path).ok()?;
    let mut h = blake3::Hasher::new();
    h.update(b"local-import-set-partial-v1"); h.update(&olen.to_le_bytes()); h.update(&oh);
    let mut present = [false; 5];
    for (slot, p) in comp_paths.iter().enumerate() {
        match local_policy_hash_regular_file(p) {
            Ok((len, dig)) => { present[slot] = true; h.update(&[1u8]); h.update(&len.to_le_bytes()); h.update(&dig); }
            // A legitimately absent optional companion binds presence `0`; every other I/O
            // error (permission, directory raced in, broken symlink, …) fails closed.
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => { h.update(&[0u8]); }
            Err(_) => return None,
        }
    }
    // Required companions fail closed: `.ilean` always; `.olean.server`/`.olean.private` for a
    // dep that compiles as a `module`; a torn module set (exactly one of the two) for an
    // external dep of unknown provenance.
    if !present[2] || (dep_is_module == Some(true) && (!present[0] || !present[1])) || (dep_is_module.is_none() && present[0] != present[1]) { return None; }
    Some(format!("part:{}", h.finalize().to_hex()))
}

#[allow(clippy::too_many_arguments)]
pub(super) fn try_compute_initial_module_action_keys(
    store: &TurboStore,
    cfg: &ProjectConfig,
    dag: &ModuleDag,
    node: &ModuleNode,
    trust_domain: &str,
    preserve_project: bool,
    ext_tier_digests: &HashMap<String, ModuleArtifactTierDigests>,
    ext_csimp_obs: &BTreeMap<String, crate::kernel::CompiledModuleCsimpObservation>,
    memo_on_disk_digests: &mut HashMap<String, Option<ModuleArtifactTierDigests>>,
    memo_on_disk_csimp: &mut BTreeMap<String, crate::kernel::CompiledModuleCsimpObservation>,
) -> Option<(String, Option<String>)> {
    let (vis_map, is_mod_map) = compute_node_dep_visibility_map(cfg, dag, node);
    let select_dig = |m: &str, tiers: &ModuleArtifactTierDigests| -> String {
        let vis = vis_map.get(m).copied().unwrap_or(DepImportVisibility::All);
        let dep_is_mod = is_mod_map.get(m).copied().unwrap_or(false);
        tiers.for_visibility(vis, node.is_module && dep_is_mod)
    };
    let mut dep_digests_map: BTreeMap<String, String> = BTreeMap::new();
    let mut dep_work: VecDeque<&str> = VecDeque::new();
    for d in &node.direct_dag_deps {
        dep_work.push_back(d);
    }
    for (ext_m, _) in &node.external_olean_deps {
        let tiers = ext_tier_digests.get(ext_m)?;
        dep_digests_map.insert(ext_m.clone(), select_dig(ext_m, tiers));
    }
    while let Some(cur_dep) = dep_work.pop_front() {
        if dep_digests_map.contains_key(cur_dep) {
            continue;
        }
        let dep_node = dag.nodes.get(cur_dep)?;
        let tiers_opt = if let Some(cached) = memo_on_disk_digests.get(cur_dep) {
            cached.clone()
        } else {
            let preserve_dep = preserve_project
                || package_is_read_only(&cfg.root_pkg.pkg_root, &dep_node.pkg_root);
            let computed = if validate_materialized_module_artifacts(dep_node, preserve_dep) {
                compute_module_artifact_tier_digests_with_policy(&dep_node.olean_path, preserve_dep)
                    .ok()
            } else {
                None
            };
            memo_on_disk_digests.insert(cur_dep.to_string(), computed.clone());
            computed
        };
        let tiers = tiers_opt?;
        let dep_full_dig = tiers.full.clone();
        if !memo_on_disk_csimp.contains_key(cur_dep) {
            let ck = crate::zygote::csimp_observation_cache_action_key(&dep_full_dig);
            if let Ok(Some(outs)) = store.get_cached_action(&ck, trust_domain) {
                if let Ok(Some(obs)) = crate::zygote::read_cached_csimp_posture_blob(store, &outs) {
                    memo_on_disk_csimp.insert(cur_dep.to_string(), obs);
                }
            }
        }
        dep_digests_map.insert(cur_dep.to_string(), select_dig(cur_dep, &tiers));
        for sub_d in &dep_node.direct_dag_deps {
            if !dep_digests_map.contains_key(sub_d) {
                dep_work.push_back(sub_d);
            }
        }
        for (ext_m, _) in &dep_node.external_olean_deps {
            let etiers = ext_tier_digests.get(ext_m)?;
            dep_digests_map
                .entry(ext_m.clone())
                .or_insert_with(|| select_dig(ext_m, etiers));
        }
    }
    let dep_digests_vec: Vec<(String, String)> = dep_digests_map.into_iter().collect();
    let raw_imp_dynlibs = compute_module_raw_import_dynlibs(dag, node);
    let mut dynlib_digests: Vec<(String, String)> = Vec::with_capacity(raw_imp_dynlibs.len());
    for dp in &raw_imp_dynlibs {
        let bytes = fs::read(dp).ok()?;
        let tag = dp
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or("dynlib")
            .to_string();
        dynlib_digests.push((tag, blake3::hash(&bytes).to_hex().to_string()));
    }
    let mut combined_obs = ext_csimp_obs.clone();
    for (k, v) in memo_on_disk_csimp.iter() {
        combined_obs.insert(k.clone(), v.clone());
    }
    let dep_csimp_posture = compute_dep_csimp_posture_for_node(dag, node, &combined_obs).0;
    compute_module_cas_key_pair_with_dynlibs_and_csimp(
        cfg,
        node,
        &dep_digests_vec,
        node.needs_c,
        !node.needs_c,
        &dynlib_digests,
        dep_csimp_posture.as_deref(),
    )
    .ok()
}

#[cfg(test)]
#[allow(clippy::too_many_arguments)]
pub(super) fn compute_module_b_levels(
    store: &TurboStore,
    cfg: &ProjectConfig,
    dag: &ModuleDag,
    tainted_elab_host_effect_mods: &HashSet<String>,
    dependents: &BTreeMap<String, Vec<String>>,
    trust_domain: &str,
    preserve_project: bool,
    ext_tier_digests: &HashMap<String, ModuleArtifactTierDigests>,
) -> HashMap<String, u64> {
    let empty_ext_csimp = BTreeMap::new();
    compute_module_priorities(
        store,
        cfg,
        dag,
        tainted_elab_host_effect_mods,
        dependents,
        trust_domain,
        preserve_project,
        ext_tier_digests,
        &empty_ext_csimp,
        None,
    )
    .unwrap()
    .into_iter()
    .map(|(name, (_, level))| (name, level))
    .collect()
}

#[allow(clippy::too_many_arguments)]
fn compute_module_priorities(
    store: &TurboStore,
    cfg: &ProjectConfig,
    dag: &ModuleDag,
    tainted_elab_host_effect_mods: &HashSet<String>,
    dependents: &BTreeMap<String, Vec<String>>,
    trust_domain: &str,
    preserve_project: bool,
    ext_tier_digests: &HashMap<String, ModuleArtifactTierDigests>,
    ext_csimp_obs: &BTreeMap<String, crate::kernel::CompiledModuleCsimpObservation>,
    skip_mods: Option<&HashSet<String>>,
) -> Result<HashMap<String, (usize, u64)>> {
    use crate::dag_scheduler::{admitted_order, CriticalPathWeightScheduler, ScheduleNode};
    let mut memo_on_disk_digests: HashMap<String, Option<ModuleArtifactTierDigests>> =
        HashMap::new();
    let mut memo_on_disk_csimp: BTreeMap<String, crate::kernel::CompiledModuleCsimpObservation> =
        BTreeMap::new();
    let names: Vec<_> = dag.nodes.keys().collect();
    let ids: HashMap<_, _> = names.iter().enumerate().map(|(id, name)| (*name, id)).collect();
    let mut nodes = Vec::with_capacity(names.len());
    // Skip O(N * |ext_deps|) key hashing when the store has no cached `module_unit` durations
    // (cold builds) or when a node's external closure is Mathlib-sized (>256 deps, where hashing
    // 2,600+ deps serially per module costs seconds just for a heuristic scheduler weight).
    let store_has_durations = store.has_any_module_unit_action(trust_domain);
    for (mod_name, node) in &dag.nodes {
        let skipped = skip_mods.is_some_and(|s| s.contains(mod_name));
        let mut cached_dur: Option<u64> = skipped.then_some(1);
        if !skipped
            && store_has_durations
            && node.external_olean_deps.len() <= 256
            && !tainted_elab_host_effect_mods.contains(mod_name)
        {
            if let Some((mod_key, fallback_c_key)) = try_compute_initial_module_action_keys(
                store,
                cfg,
                dag,
                node,
                trust_domain,
                preserve_project,
                ext_tier_digests,
                ext_csimp_obs,
                &mut memo_on_disk_digests,
                &mut memo_on_disk_csimp,
            ) {
                cached_dur = store.get_cached_action_duration_ms(&mod_key, trust_domain);
                if cached_dur.is_none() {
                    if let Some(ref c_key) = fallback_c_key {
                        cached_dur = store.get_cached_action_duration_ms(c_key, trust_domain);
                    }
                }
            }
        }
        let weight = cached_dur.unwrap_or_else(|| {
            fs::metadata(&node.src_path)
                .map(|m| m.len().max(1))
                .unwrap_or(1)
        });
        nodes.push(ScheduleNode {
            id: ids[mod_name],
            deps: Vec::new(),
            weight: weight.max(1),
        });
    }
    for (parent, children) in dependents {
        for child in children {
            nodes[ids[child]].deps.push(ids[parent]);
        }
    }
    let scheduler = CriticalPathWeightScheduler::new(&nodes);
    let order = admitted_order(&scheduler, &nodes)
        .map_err(|err| anyhow::anyhow!("Invalid module schedule: {err:?}"))?;
    Ok(order
        .into_iter()
        .enumerate()
        .map(|(rank, id)| {
            let level = scheduler.levels.get(&id).copied().unwrap_or(0);
            (names[id].clone(), (nodes.len() - rank, level))
        })
        .collect())
}

pub(super) type StagedCasBlobItems = Vec<(String, Vec<u8>, String, String, u64)>;

pub(super) fn read_consistent_module_cas_blobs_locked(
    canon_project_dir: &Path,
    node: &ModuleNode,
) -> Result<StagedCasBlobItems> {
    let base_dir = if node.pkg_root.starts_with(canon_project_dir) {
        canon_project_dir
    } else {
        &node.pkg_root
    };
    let lock = PUBLISH_LOCK.get_or_init(|| Mutex::new(()));
    let _guard = lock
        .lock()
        .map_err(|_| anyhow::anyhow!("Module artifact publication mutex poisoned"))?;
    let preserve_lake = crate::lake_build::worktree_auto_link_disabled(canon_project_dir)
        || package_is_read_only(canon_project_dir, &node.pkg_root);
    let _flock_guard = acquire_publish_flock_mode(&node.pkg_root, false, preserve_lake)?;
    let artifact_files = collect_module_artifact_paths(node);
    let paths: Vec<_> = artifact_files.iter().map(|(_, p)| p.clone()).collect();
    _flock_guard.read_consistent(&paths, || {
        let mut items = Vec::with_capacity(artifact_files.len());
        for (kind, abs_path) in artifact_files {
            let bytes = fs::read(&abs_path)?;
            let sz = bytes.len() as u64;
            let rel_path = abs_path
                .strip_prefix(base_dir)
                .unwrap_or(&abs_path)
                .to_string_lossy()
                .replace('\\', "/");
            items.push((String::new(), bytes, kind.to_string(), rel_path, sz));
        }
        Ok(items)
    })
}

/// Fail-closed primary + C-superset CAS lookup helper shared by parallel wave pre-pass
/// and unit tests: any primary or fallback lookup error is propagated immediately without
/// falling through to the alternate key or silently retrying.
fn lookup_normal_cas_action_with<F>(
    mod_key: &str,
    fallback_c_key: Option<&str>,
    mut get: F,
) -> Result<Option<Vec<BlobEntry>>>
where
    F: FnMut(&str) -> Result<Option<Vec<BlobEntry>>>,
{
    match get(mod_key)? {
        Some(outputs) => Ok(Some(outputs)),
        None => match fallback_c_key {
            Some(c_key) => get(c_key),
            None => Ok(None),
        },
    }
}

/// Read-only on-disk verification of a single CAS-hit module under a caller-held
/// `PUBLISH_LOCK` and shared per-package `PublishFlockGuard`.
pub(super) fn verify_cas_outputs_on_disk_consistent(
    flock: &crate::shm_cache::PublishFlockGuard,
    node: &ModuleNode,
    target_root: &Path,
    checked_outputs: &[BlobEntry],
    max_lakefile_mtime: Option<std::time::SystemTime>,
    allow_shm_hash: bool,
) -> Result<Option<ModuleArtifactTierDigests>> {
    let expected_set: HashSet<PathBuf> = checked_outputs.iter().map(|e| target_root.join(&e.rel_path)).collect();
    let mut paths: Vec<PathBuf> = olean_artifact_paths(&node.olean_path).into_iter().map(|(_, p)| p).collect();
    paths.extend(checked_outputs.iter().map(|e| target_root.join(&e.rel_path)));
    flock.read_consistent(&paths, || {
        if max_lakefile_mtime.is_some_and(|lm| fs::metadata(&node.olean_path).and_then(|m| m.modified()).ok().is_none_or(|om| om < lm))
            || (!node.needs_c && fs::symlink_metadata(&node.c_path).is_ok())
            || olean_artifact_paths(&node.olean_path).iter().any(|(_, ap)| !expected_set.contains(ap) && fs::symlink_metadata(ap).is_ok())
        {
            return Ok(None);
        }
        let mut verified = HashMap::with_capacity(checked_outputs.len());
        let ok = validate_materialized_module_artifacts(node, false) && checked_outputs.iter().all(|entry| {
            let p = target_root.join(&entry.rel_path);
            hash_single_artifact_file_cached(&p, false, allow_shm_hash).is_ok_and(|h| {
                let m = h.stat.size == entry.size_bytes && blake3::Hash::from(h.blake3).to_hex().as_str() == entry.blob_hash;
                if m { verified.insert(p, h.blake3); }
                m
            })
        });
        if !ok { return Ok(None); }
        let art_paths = olean_artifact_paths(&node.olean_path);
        let direct: Option<Vec<Option<[u8; 32]>>> = art_paths.iter().map(|(_, ap)| {
            verified.get(ap).copied().map(Some).or_else(|| fs::symlink_metadata(ap).is_err().then_some(None))
        }).collect();
        if let Some(dh) = direct.filter(|h| h[0].is_some()) {
            Ok(Some(ModuleArtifactTierDigests {
                full: compose_tagged_artifact_digest(b"olean-art-v2\n", &art_paths, &dh, &[0, 1, 2, 3, 4, 5]),
                dep_export: compose_tagged_artifact_digest(b"olean-export-v2\n", &art_paths, &dh, &[0, 4, 5]),
                dep_meta: compose_tagged_artifact_digest(b"olean-meta-v1\n", &art_paths, &dh, &[0, 4, 5]),
            }))
        } else {
            compute_module_artifact_tier_digests_locked(&node.olean_path, Some(flock)).map(Some)
        }
    })
}

/// Parallel read-only on-disk verification for a ready frontier of CAS-hit modules
/// (`V4-PARALLEL-CAS-VERIFY`). Groups by `pkg_root` so at most ONE shared package
/// flock is held at a time (preventing cross-package hard-link flock cycles with
/// concurrent publishers), captures/re-enters `ThreadShmScope` on every scoped worker,
/// and falls back inline on thread-spawn failure.
pub(super) fn verify_cas_batch_parallel(
    items: &[(&ModuleNode, &Path, &[BlobEntry])],
    max_lakefile_mtime: Option<std::time::SystemTime>,
    allow_shm_hash: bool,
) -> Result<Vec<Result<Option<ModuleArtifactTierDigests>>>> {
    if items.is_empty() { return Ok(Vec::new()); }
    let shm_scope = crate::shm_cache::ThreadShmScope::capture();
    let mut by_pkg: BTreeMap<&Path, Vec<usize>> = BTreeMap::new();
    for (idx, (node, _, _)) in items.iter().enumerate() {
        by_pkg.entry(node.pkg_root.as_path()).or_default().push(idx);
    }
    let lock = PUBLISH_LOCK.get_or_init(|| Mutex::new(()));
    let _guard = lock.lock().map_err(|_| anyhow::anyhow!("Module artifact publication mutex poisoned"))?;
    let mut out: Vec<Option<Result<Option<ModuleArtifactTierDigests>>>> = (0..items.len()).map(|_| None).collect();
    let max_threads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4).min(16);
    for (pkg_root, indices) in by_pkg {
        let flock = acquire_publish_flock_mode(pkg_root, false, false)?;
        let n_workers = max_threads.min(indices.len());
        let chunk_size = indices.len().div_ceil(n_workers);
        let flock_ref = &flock;
        let shm_ref = &shm_scope;
        std::thread::scope(|s| {
            let mut handles = Vec::new();
            let mut inline_chunks = Vec::new();
            for (chunk_idx, chunk) in indices.chunks(chunk_size).enumerate() {
                match std::thread::Builder::new().name(format!("tl-cas-verify-{chunk_idx}")).spawn_scoped(s, move || {
                    let _shm_guard = shm_ref.enter();
                    chunk.iter().map(|&idx| {
                        let (node, target_root, checked_outputs) = items[idx];
                        (idx, verify_cas_outputs_on_disk_consistent(flock_ref, node, target_root, checked_outputs, max_lakefile_mtime, allow_shm_hash))
                    }).collect::<Vec<_>>()
                }) {
                    Ok(h) => handles.push(h),
                    Err(_) => inline_chunks.push(chunk),
                }
            }
            for chunk in inline_chunks {
                for &idx in chunk {
                    let (node, target_root, checked_outputs) = items[idx];
                    out[idx] = Some(verify_cas_outputs_on_disk_consistent(flock_ref, node, target_root, checked_outputs, max_lakefile_mtime, allow_shm_hash));
                }
            }
            for h in handles {
                if let Ok(res) = h.join() {
                    for (idx, r) in res { out[idx] = Some(r); }
                }
            }
        });
    }
    Ok(out.into_iter().map(|slot| slot.unwrap_or_else(|| Ok(None))).collect())
}

/// Cross-worktree pre-compile singleflight lease (`V4-CROSS-WORKTREE-SINGLEFLIGHT`).
/// Uses `<store_root>/inflight_v1/<hash>.lock` (disjoint from `singleflight/` used during CAS
/// commit) plus `.wait`/`.done` markers so waiting peer worktrees prompt immediate CAS flush.
pub(super) struct InflightModuleLease {
    lock_file: fs::File,
    wait_path: PathBuf,
    done_path: PathBuf,
}

impl InflightModuleLease {
    pub(super) fn has_waiter(&self) -> bool { self.wait_path.exists() }
    pub(super) fn mark_committed(&self) {
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt;
            let _ = fs::OpenOptions::new().create(true).write(true).mode(0o600).open(&self.done_path);
        }
    }
}

impl Drop for InflightModuleLease {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.wait_path);
        #[cfg(unix)]
        unsafe {
            use std::os::unix::io::AsRawFd;
            libc::flock(self.lock_file.as_raw_fd(), libc::LOCK_UN);
        }
    }
}

pub(super) enum InflightAcquireOutcome {
    Leader(InflightModuleLease),
    FollowerWoke,
    Cancelled,
    Bypass,
}

#[cfg(unix)]
pub(super) fn try_acquire_or_wait_inflight_module(
    store_root: &Path,
    trust_domain: &str,
    mod_key: &str,
    cancel_flag: &std::sync::atomic::AtomicBool,
    allow_done_shortcut: bool,
) -> InflightAcquireOutcome {
    use std::os::unix::{fs::OpenOptionsExt, io::AsRawFd};
    if cancel_flag.load(Ordering::SeqCst) { return InflightAcquireOutcome::Cancelled; }
    let dir = store_root.join("inflight_v1");
    if fs::create_dir_all(&dir).is_err() { return InflightAcquireOutcome::Bypass; }
    let key_hex = blake3::hash(format!("{trust_domain}:{mod_key}").as_bytes()).to_hex().to_string();
    let (lock_path, wait_path, done_path) = (dir.join(format!("{key_hex}.lock")), dir.join(format!("{key_hex}.wait")), dir.join(format!("{key_hex}.done")));
    let Ok(file) = fs::OpenOptions::new().create(true).read(true).write(true).mode(0o600).open(&lock_path) else {
        return InflightAcquireOutcome::Bypass;
    };
    let fd = file.as_raw_fd();
    if unsafe { libc::flock(fd, libc::LOCK_EX | libc::LOCK_NB) } == 0 {
        if allow_done_shortcut && done_path.exists() {
            unsafe { libc::flock(fd, libc::LOCK_UN); }
            return InflightAcquireOutcome::FollowerWoke;
        }
        let _ = fs::remove_file(&done_path);
        return InflightAcquireOutcome::Leader(InflightModuleLease { lock_file: file, wait_path, done_path });
    }
    while !cancel_flag.load(Ordering::SeqCst) {
        if !wait_path.exists() {
            let _ = fs::OpenOptions::new().create(true).write(true).mode(0o600).open(&wait_path);
        }
        if unsafe { libc::flock(fd, libc::LOCK_SH | libc::LOCK_NB) } == 0 {
            unsafe { libc::flock(fd, libc::LOCK_UN); }
            return InflightAcquireOutcome::FollowerWoke;
        }
        std::thread::sleep(std::time::Duration::from_millis(5));
    }
    InflightAcquireOutcome::Cancelled
}

#[cfg(not(unix))]
pub(super) fn try_acquire_or_wait_inflight_module(_: &Path, _: &str, _: &str, _: &std::sync::atomic::AtomicBool, _: bool) -> InflightAcquireOutcome {
    InflightAcquireOutcome::Bypass
}

pub(super) fn commit_staged_module_cas_entry(
    store: &mut TurboStore,
    mod_action_key: &str,
    toolchain: &str,
    trust_domain: &str,
    pin_level: i64,
    dur_ms: i64,
    blob_items: StagedCasBlobItems,
) -> Result<Vec<BlobEntry>> {
    match store.acquire_singleflight(mod_action_key, toolchain, "module_unit", trust_domain)? {
        SingleflightOutcome::Leader(mut lease) => {
            let _pub_guard = crate::db::acquire_cas_publication_guard(&store.root)?;
            let ingest = (trust_domain == "trusted")
                .then(|| store.native_ingest_guard())
                .transpose()?;
            let entries = store.stage_blob_batch(&blob_items, trust_domain, pin_level, ingest.as_ref().map(|g| (g, &mut lease)))?;
            if let Err(e) = store.publish_action(&lease, &entries, dur_ms, 0, 0, trust_domain) {
                store.remove_singleflight_done(&lease.action_key);
                drop(lease);
                return Err(e);
            }
            Ok(entries)
        }
        SingleflightOutcome::CacheHit { outputs, .. } => Ok(outputs),
    }
}

/// `W2-C05-BATCH-CAS`: one `CasHashFinished` result buffered for grouped publication.
pub(super) struct PendingCasCommit { mod_name: String, mod_key: String, dur_ms: i64, hashed_items: StagedCasBlobItems }

/// Flush triggers: 64 buffered modules or 64 MiB of pending blob bytes.
const W2_CAS_BATCH_MAX_MODULES: usize = 64;
const W2_CAS_BATCH_MAX_BYTES: usize = 64 * 1024 * 1024;

/// Acquisition plan for one buffered batch: the unique pending indices ordered by action key
/// (so concurrent batches always take `acquire_singleflight` leases in one global sorted order —
/// deadlock-free — and duplicate keys never re-`flock` their own held lease) plus, for every
/// input index, the first occurrence it mirrors for result scatter.
fn w2_batch_acquire_order(pending: &[PendingCasCommit]) -> (Vec<usize>, Vec<usize>) {
    let (mut first_of, mut unique) = (Vec::<usize>::with_capacity(pending.len()), Vec::new());
    let mut seen: HashMap<&str, usize> = HashMap::with_capacity(pending.len());
    for (i, p) in pending.iter().enumerate() {
        let f = *seen.entry(p.mod_key.as_str()).or_insert(i); first_of.push(f); if f == i { unique.push(i); }
    }
    unique.sort_by(|&a, &b| pending[a].mod_key.cmp(&pending[b].mod_key));
    (unique, first_of)
}

/// Publish every buffered module in ONE guarded batch: singleflight leases are acquired per
/// module (`CacheHit` entries skip cleanly), then [`TurboStore::stage_and_publish_module_cas_batch`]
/// commits all leader rows in one SQLite transaction. Returns `(mod_name, mod_key, entries)` per
/// input, in input order.
pub(super) fn commit_staged_module_cas_batch(
    store: &mut TurboStore, mut pending: Vec<PendingCasCommit>, toolchain: &str, trust_domain: &str, pin_level: i64,
) -> Result<Vec<(String, String, Vec<BlobEntry>)>> {
    let (unique, first_of) = w2_batch_acquire_order(&pending);
    let names: Vec<(String, String)> = pending.iter().map(|p| (p.mod_name.clone(), p.mod_key.clone())).collect();
    let (mut leader_orig, mut leaders, mut hits) = (Vec::with_capacity(unique.len()), Vec::with_capacity(unique.len()), Vec::new());
    for &i in &unique {
        let p = &mut pending[i];
        match store.acquire_singleflight(&p.mod_key, toolchain, "module_unit", trust_domain)? {
            SingleflightOutcome::Leader(lease) => { leader_orig.push(i); leaders.push((lease, crate::db::ModuleCasBatchItem { action_key: std::mem::take(&mut p.mod_key), dur_ms: p.dur_ms, blob_items: std::mem::take(&mut p.hashed_items) })); }
            SingleflightOutcome::CacheHit { outputs, .. } => hits.push((i, outputs)),
        }
    }
    let mut out: Vec<Option<Vec<BlobEntry>>> = vec![None; pending.len()];
    let committed = store.stage_and_publish_module_cas_batch(&leaders, trust_domain, pin_level);
    if committed.is_err() { for (_, item) in &leaders { store.remove_singleflight_done(&item.action_key); } }
    // Scatter each leader's published entries to its exact original input index(es): cache hits
    // interleave the input, so committed results are dense over leaders, not over inputs.
    for (entries, &i) in committed?.into_iter().zip(&leader_orig) { out[i] = Some(entries); }
    for (i, outputs) in hits { out[i] = Some(outputs); }
    for (i, f) in first_of.into_iter().enumerate() { if i != f { out[i] = out[f].clone(); } }
    Ok(names.into_iter().zip(out).map(|((n, k), e)| (n, k, e.expect("batch entry committed or cache-hit"))).collect())
}

/// Flush buffered `CasHashFinished` commits as one grouped batch, then push each committed
/// module action to the remote cache exactly as the per-module path does.
#[allow(clippy::too_many_arguments)]
fn flush_pending_cas_commits(
    store: &mut TurboStore, pending: Vec<PendingCasCommit>, toolchain: &str, trust_domain: &str, pin_level: i64, dag: &ModuleDag,
    remote: Option<(&str, Option<&str>)>, remote_manifest_cache: &mut Option<crate::pack::DeltaManifest>, push_remote: bool, is_untrusted: bool,
) -> Result<()> {
    let committed = commit_staged_module_cas_batch(store, pending, toolchain, trust_domain, pin_level)?;
    if let Some((rem_url, token)) = remote.filter(|_| push_remote) {
        for (mod_name, mod_key, _) in &committed {
            let replay_dig = dag.nodes.get(mod_name).and_then(|n| compute_replayed_olean_ilean_digest(&n.olean_path).ok());
            let _ = crate::pack::try_push_remote_module_action(store, rem_url, token, remote_manifest_cache, mod_key, mod_name, replay_dig.as_deref(), trust_domain, is_untrusted);
        }
    }
    Ok(())
}

#[derive(Debug, Clone, Default, serde::Serialize, serde::Deserialize)]
pub struct HydrateTracesReport {
    pub packages_scanned: usize,
    pub packages_updated: usize,
    pub modules_scanned: usize,
    pub modules_verified: usize,
    pub entries_written: usize,
    pub modules_stale_or_unverified: usize,
    pub elapsed_ms: u128,
}

pub(crate) fn discover_all_package_module_specs(
    pkg: &PackageConfig,
    is_root_pkg: bool,
) -> Vec<DiscoveredModuleSpec> {
    let mut seen_mods: HashSet<String> = HashSet::new();
    let mut out: Vec<DiscoveredModuleSpec> = Vec::new();
    let pkg_src_base = pkg.pkg_root.join(&pkg.src_dir);
    for lib in &pkg.libs {
        let lib_src = match &lib.src_dir {
            Some(sd) => pkg_src_base.join(sd),
            None => pkg_src_base.clone(),
        };
        let mut globs = lib.globs.clone();
        if globs.is_empty() {
            for r in &lib.roots {
                globs.push(GlobSpec::One(r.clone()));
            }
        }
        // Mirror `lib_can_build_module` (`LeanLib.isBuildableModule`): any submodule under a root
        // selected by `lib.globs` is buildable by this library even when `globs` defaulted to
        // `Glob.one root` (e.g. `[[lean_lib]] name = "Aesop"` without explicit `globs`).
        for r in &lib.roots {
            let root_selected = globs.iter().any(|g| match g {
                GlobSpec::One(x) => r == x,
                GlobSpec::Submodules(p) => r.starts_with(&format!("{p}.")),
                GlobSpec::AndSubmodules(p) => r == p || r.starts_with(&format!("{p}.")),
            });
            if root_selected {
                let root_and_sub = GlobSpec::AndSubmodules(r.clone());
                if !globs.contains(&root_and_sub) {
                    globs.push(root_and_sub);
                }
            }
        }
        for g in &globs {
            if let Ok(pairs) = expand_glob_in_dir(&lib_src, g, false) {
                for (mod_name, _) in pairs {
                    if seen_mods.insert(mod_name.clone()) {
                        if let Some(spec) = resolve_module_in_package(pkg, is_root_pkg, &mod_name) {
                            out.push(spec);
                        }
                    }
                }
            }
        }
    }
    for exe in &pkg.exes {
        if !exe.root.is_empty() && seen_mods.insert(exe.root.clone()) {
            if let Some(spec) = resolve_module_in_package(pkg, is_root_pkg, &exe.root) {
                out.push(spec);
            }
        }
    }
    out
}

pub fn hydrate_project_traces(project_dir: &Path) -> Result<HydrateTracesReport> {
    hydrate_project_traces_with_store(project_dir, None)
}

/// Kernel-audited root-package entries of `existing` that hydration did not re-insert (`written`)
/// and that still describe the disk: same workspace headers and Lake inputs, the `.lean` source and
/// `.olean` artifact set hash to the entry, and `store` still holds the audit of that `.olean`.
pub(crate) fn preserved_audited_root_entries(
    store: &TurboStore,
    cfg: &ProjectConfig,
    existing: &VerifiedDepManifest,
    root_specs: &[DiscoveredModuleSpec],
    written: &[(String, VerifiedDepModuleEntry)],
    lake_inputs: &str,
) -> Vec<(String, VerifiedDepModuleEntry)> {
    if existing.toolchain != cfg.toolchain
        || existing.lean_githash != cfg.lean_githash
        || existing.pkg_config_digest != cfg.root_pkg.config_digest
        || existing.workspace_config_digest != cfg.canonical_config_digest
        || existing.allowed_axioms != crate::splitter::allowed_axioms()
        || existing.kernel_policy_digest != crate::splitter::current_policy_identity()
    {
        return Vec::new();
    }
    let written: HashSet<&str> = written.iter().map(|(rel, _)| rel.as_str()).collect();
    let (lp, _) = build_lean_search_path(cfg, false);
    let mut batch = ReplayLookupBatchCache::new(store, cfg, &lp);
    let mut out = Vec::new();
    for spec in root_specs {
        let rel_src = spec_rel_src(spec);
        let Some(entry) = existing.modules.get(&rel_src) else {
            continue;
        };
        let olean = spec_olean_path(spec);
        if !written.contains(rel_src.as_str())
            && entry.kernel_audited
            && entry.lake_inputs_digest == lake_inputs
            && fs::read(&spec.src_path)
                .is_ok_and(|raw| blake3::hash(&raw).to_hex().as_str() == entry.src_blake3)
            && compute_olean_artifact_set_digest_with_policy(&olean, true)
                .is_ok_and(|dig| dig == entry.olean_artifact_digest)
            && batch.is_audited_in_store(store, cfg, &lp, &spec.module_name, &olean)
        {
            out.push((rel_src, entry.clone()));
        }
    }
    out
}

pub(crate) fn hydrate_project_traces_with_store(
    project_dir: &Path,
    store_opt: Option<&TurboStore>,
) -> Result<HydrateTracesReport> {
    reset_lake_inputs_tag_memo();
    let t0 = std::time::Instant::now();
    let canon_dir = project_dir
        .canonicalize()
        .unwrap_or_else(|_| project_dir.to_path_buf());
    anyhow::ensure!(
        !crate::lake_build::worktree_auto_link_disabled(&canon_dir),
        "Worktree opt-out (`[worktree] auto_link = false` or `TURBO_LEAN_NO_WORKTREE_LINK=1`) prevents writing hydrated trace manifests in {}",
        canon_dir.display()
    );
    let cfg = resolve_project_config(&canon_dir)?;
    anyhow::ensure!(
        !cfg.lean_bin.as_os_str().is_empty() && cfg.lean_githash != "lean-not-installed",
        "Cannot hydrate verified traces in {} without an installed Lean toolchain (`{}`)",
        canon_dir.display(),
        cfg.toolchain
    );
    enforce_project_olean_githash_gate(
        &canon_dir,
        &cfg.toolchain,
        &cfg.lean_bin,
        &cfg.lean_githash,
        &[],
    )?;
    let expected_lake_inputs = workspace_lake_inputs_digest(&cfg)?;
    let allowed_axioms = crate::splitter::allowed_axioms();
    let kernel_policy_digest = crate::splitter::current_policy_identity();

    let mut report = HydrateTracesReport::default();
    let mut scanned_pkgs: Vec<&PackageConfig> = Vec::new();
    let mut root_specs: Vec<DiscoveredModuleSpec> = Vec::new();
    let mut pkg_specs: Vec<(&PackageConfig, bool, Vec<DiscoveredModuleSpec>)> = Vec::new();
    for (is_root, pkg) in
        std::iter::once((true, &cfg.root_pkg)).chain(cfg.dep_pkgs.iter().map(|dp| (false, dp)))
    {
        if package_is_read_only(&canon_dir, &pkg.pkg_root) {
            continue;
        }
        report.packages_scanned += 1;
        scanned_pkgs.push(pkg);
        let assurance = if is_root {
            discover_trusted_assurance_surface(&pkg.pkg_root, pkg, &allowed_axioms)
        } else {
            TrustedAssuranceSurface::default()
        };
        let specs = discover_all_package_module_specs(pkg, is_root);
        if is_root {
            root_specs.clone_from(&specs);
        }
        let built_specs: Vec<DiscoveredModuleSpec> = specs
            .into_iter()
            .filter(|s| {
                !assurance.mod_names.contains(&s.module_name) && spec_olean_path(s).is_file()
            })
            .collect();
        report.modules_scanned += built_specs.len();
        if !built_specs.is_empty() {
            pkg_specs.push((pkg, is_root, built_specs));
        }
    }

    // Load existing package manifests to reuse stat-fingerprinted artifact digests in O(1) stat time
    // and to keep root-package kernel audits this run does not re-verify.
    let mut existing_manifests: HashMap<PathBuf, VerifiedDepManifest> = HashMap::new();
    for pkg in &scanned_pkgs {
        let mpath = pkg
            .pkg_root
            .join(".lake/build/.turbo_verified_sources.json");
        if let Ok(bytes) = fs::read(&mpath) {
            if let Ok(m) = serde_json::from_slice::<VerifiedDepManifest>(&bytes) {
                if m.pkg_name == pkg.name
                    && m.toolchain == cfg.toolchain
                    && m.lean_githash == cfg.lean_githash
                    && m.pkg_config_digest == pkg.config_digest
                {
                    existing_manifests.insert(pkg.pkg_root.clone(), m);
                }
            }
        }
    }

    // Only root-package entries ever carry `kernel_audited`. Without a store nothing confirms them.
    let preserved_root_entries = |written: &[(String, VerifiedDepModuleEntry)]| match (
        store_opt,
        existing_manifests.get(&cfg.root_pkg.pkg_root),
    ) {
        (Some(st), Some(m)) => {
            preserved_audited_root_entries(st, &cfg, m, &root_specs, written, &expected_lake_inputs)
        }
        _ => Vec::new(),
    };

    let write_manifests_without_verified_modules = |pkgs: &[&PackageConfig]| -> Result<usize> {
        let mut preserved_count = 0usize;
        for pkg in pkgs {
            if package_is_read_only(&canon_dir, &pkg.pkg_root) {
                continue;
            }
            let build_dir = pkg.pkg_root.join(".lake/build");
            let manifest_path = build_dir.join(".turbo_verified_sources.json");
            let is_root = pkg.pkg_root == cfg.root_pkg.pkg_root;
            let preserved = if is_root {
                preserved_root_entries(&[])
            } else {
                Vec::new()
            };
            if is_root && (!expected_lake_inputs.is_empty() || !preserved.is_empty()) {
                preserved_count += preserved.len();
                let _ = fs::create_dir_all(&build_dir);
                let manifest = VerifiedDepManifest {
                    pkg_name: pkg.name.clone(),
                    toolchain: cfg.toolchain.clone(),
                    lean_githash: cfg.lean_githash.clone(),
                    pkg_config_digest: pkg.config_digest.clone(),
                    lake_inputs_digest: expected_lake_inputs.clone(),
                    workspace_config_digest: cfg.canonical_config_digest.clone(),
                    allowed_axioms: allowed_axioms.clone(),
                    kernel_policy_digest: kernel_policy_digest.clone(),
                    modules: preserved.into_iter().collect(),
                    cfg: None,
                    dep_import_memo: DepImportMemo::default(),
                };
                let json_bytes = serde_json::to_vec(&manifest)?;
                let tmp_path = build_dir.join(format!(
                    ".turbo_verified_sources.{}.{}.tmp",
                    std::process::id(),
                    crate::pack::next_tmp_id()
                ));
                write_file_atomic(&tmp_path, &json_bytes)?;
                fs::rename(&tmp_path, &manifest_path)?;
            } else {
                let _ = fs::remove_file(&manifest_path);
            }
        }
        Ok(preserved_count)
    };

    if pkg_specs.is_empty() {
        report.entries_written = write_manifests_without_verified_modules(&scanned_pkgs)?;
        report.elapsed_ms = t0.elapsed().as_millis();
        return Ok(report);
    }

    let mut cache = LakeClosureCache {
        ignore_mtime_skew: true,
        allow_stale_manifest_hydration: true,
        ..Default::default()
    };
    let mut verified_specs: Vec<(DiscoveredModuleSpec, PathBuf)> = Vec::new();
    for (_, _, specs) in &pkg_specs {
        for spec in specs {
            let mut visiting = HashSet::new();
            if lake_closure_export_info(&cfg, spec, false, &mut cache, &mut visiting).is_some() {
                verified_specs.push((spec.clone(), spec_olean_path(spec)));
            } else {
                report.modules_stale_or_unverified += 1;
            }
        }
    }

    if verified_specs.is_empty() {
        report.entries_written = write_manifests_without_verified_modules(&scanned_pkgs)?;
        report.elapsed_ms = t0.elapsed().as_millis();
        return Ok(report);
    }

    // Compute (src_blake3, imports, olean_artifact_digest, stat_fp) in parallel across verified modules.
    type ComputedMod = (
        PathBuf,
        String,
        String,
        bool,
        PathBuf,
        String,
        Vec<String>,
        String,
        String,
    );
    let n_threads = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(4)
        .min(verified_specs.len().max(1));
    let chunk_size = verified_specs.len().div_ceil(n_threads);
    let existing_ref = &existing_manifests;
    let computed_chunks: Vec<Vec<Option<ComputedMod>>> = std::thread::scope(|s| {
        let mut handles = Vec::with_capacity(n_threads);
        for chunk in verified_specs.chunks(chunk_size) {
            handles.push(s.spawn(move || {
                chunk
                    .iter()
                    .map(|(spec, olean_path)| {
                        let src_raw = fs::read_to_string(&spec.src_path).ok()?;
                        let hdr = parse_header_info(&src_raw);
                        if hdr.header_error.is_some() {
                            return None;
                        }
                        let src_b3 = blake3::hash(src_raw.as_bytes()).to_hex().to_string();
                        let rel_src = spec_rel_src(spec);
                        let trusted_fp_opt = olean_artifact_stat_fingerprint_for_store(olean_path);
                        let reused_dig = existing_ref
                            .get(&spec.pkg_root)
                            .and_then(|m| m.modules.get(&rel_src))
                            .and_then(|e| {
                                if !e.artifact_stat_fingerprint.is_empty()
                                    && trusted_fp_opt.as_deref()
                                        == Some(e.artifact_stat_fingerprint.as_str())
                                {
                                    Some(e.olean_artifact_digest.clone())
                                } else {
                                    None
                                }
                            });
                        let dig = match reused_dig {
                            Some(d) => d,
                            None => compute_olean_artifact_set_digest_with_policy(olean_path, true)
                                .ok()?,
                        };
                        let stat_fp = if spec.is_root_pkg {
                            String::new()
                        } else {
                            olean_artifact_stat_fingerprint_for_store(olean_path)
                                .filter(|s| Some(s.as_str()) == trusted_fp_opt.as_deref())
                                .unwrap_or_default()
                        };
                        Some((
                            spec.pkg_root.clone(),
                            spec.module_name.clone(),
                            rel_src,
                            spec.is_root_pkg,
                            olean_path.clone(),
                            src_b3,
                            hdr.imports,
                            dig,
                            stat_fp,
                        ))
                    })
                    .collect()
            }));
        }
        handles
            .into_iter()
            .map(|h| h.join().unwrap_or_default())
            .collect()
    });
    let computed: Vec<Option<ComputedMod>> = computed_chunks.into_iter().flatten().collect();

    let mut mod_digests: HashMap<(PathBuf, String), String> = HashMap::new();
    let mut ready_mods: Vec<ComputedMod> = Vec::new();
    for item in computed.into_iter().flatten() {
        mod_digests.insert((item.0.clone(), item.1.clone()), item.7.clone());
        ready_mods.push(item);
    }

    let mut prebuilt_digests: HashMap<PathBuf, String> = HashMap::new();
    let mut updates_by_pkg: HashMap<PathBuf, Vec<(String, VerifiedDepModuleEntry)>> =
        HashMap::new();
    let mut replay_audit_ctx = store_opt.map(|st| {
        let (replay_lp, _) = build_lean_search_path(&cfg, false);
        let batch = ReplayLookupBatchCache::new(st, &cfg, &replay_lp);
        (st, replay_lp, batch)
    });

    let mut rss_tick = 0u32;
    for (
        pkg_root,
        mod_name,
        rel_src,
        is_root_pkg,
        olean_path,
        src_b3,
        imports,
        olean_dig,
        stat_fp,
    ) in ready_mods
    {
        super::freshness::host_rss_guard(&mut rss_tick, "trace hydration")?;
        let mut import_pins: BTreeMap<String, String> = BTreeMap::new();
        let mut all_pins_resolved = true;
        for imp in &imports {
            let site = match resolve_importable_module_in_package(&cfg.root_pkg, true, imp) {
                Some(rs) => ImportSite::Module(Box::new(rs)),
                None => resolve_import_site(&cfg, imp),
            };
            match site {
                ImportSite::Toolchain => {}
                ImportSite::Module(sub_spec) => {
                    let sub_key = (sub_spec.pkg_root.clone(), sub_spec.module_name.clone());
                    let dig = if let Some(d) = mod_digests.get(&sub_key) {
                        d.clone()
                    } else if let Ok(d) = compute_olean_artifact_set_digest_with_policy(
                        &spec_olean_path(&sub_spec),
                        true,
                    ) {
                        mod_digests.insert(sub_key, d.clone());
                        d
                    } else {
                        all_pins_resolved = false;
                        break;
                    };
                    import_pins.insert(imp.clone(), dig);
                }
                ImportSite::Prebuilt(pb_path) => {
                    let dig = if let Some(d) = prebuilt_digests.get(&pb_path) {
                        d.clone()
                    } else if let Ok(d) =
                        compute_olean_artifact_set_digest_with_policy(&pb_path, true)
                    {
                        prebuilt_digests.insert(pb_path, d.clone());
                        d
                    } else {
                        all_pins_resolved = false;
                        break;
                    };
                    import_pins.insert(imp.clone(), dig);
                }
                ImportSite::Unresolved => {
                    all_pins_resolved = false;
                    break;
                }
            }
        }
        if !all_pins_resolved {
            report.modules_stale_or_unverified += 1;
            continue;
        }
        let prev_kernel_audited = existing_manifests
            .get(&pkg_root)
            .filter(|m| {
                m.allowed_axioms == allowed_axioms && m.kernel_policy_digest == kernel_policy_digest
            })
            .and_then(|m| m.modules.get(&rel_src))
            .is_some_and(|e| {
                e.kernel_audited && e.src_blake3 == src_b3 && e.olean_artifact_digest == olean_dig
            });
        let store_kernel_audited = is_root_pkg
            && !prev_kernel_audited
            && replay_audit_ctx.as_mut().is_some_and(|(st, lp, batch)| {
                batch.is_audited_in_store(st, &cfg, lp, &mod_name, &olean_path)
            });
        let entry = VerifiedDepModuleEntry {
            src_blake3: src_b3,
            olean_artifact_digest: olean_dig,
            lake_inputs_digest: expected_lake_inputs.clone(),
            // Never forge `kernel_audited = true` on root-package modules without replay:
            // preserve an existing matching `kernel_audited` bit (or a verified `TurboStore`
            // kernel audit when `store_opt` is provided); dependency packages only use
            // `.turbo_verified_sources.json` for freshness while `TurboStore` enforces replay.
            kernel_audited: if is_root_pkg {
                prev_kernel_audited || store_kernel_audited
            } else {
                false
            },
            import_olean_digests: import_pins,
            artifact_stat_fingerprint: stat_fp,
            ..Default::default()
        };
        report.modules_verified += 1;
        updates_by_pkg
            .entry(pkg_root)
            .or_default()
            .push((rel_src, entry));
    }

    for pkg in &scanned_pkgs {
        if package_is_read_only(&canon_dir, &pkg.pkg_root) {
            continue;
        }
        let build_dir = pkg.pkg_root.join(".lake/build");
        let manifest_path = build_dir.join(".turbo_verified_sources.json");
        let is_root = pkg.pkg_root == cfg.root_pkg.pkg_root;
        let mut entries = updates_by_pkg.remove(&pkg.pkg_root).unwrap_or_default();
        if is_root {
            let preserved = preserved_root_entries(&entries);
            entries.extend(preserved);
        }
        if entries.is_empty() && !(is_root && !expected_lake_inputs.is_empty()) {
            let _ = fs::remove_file(&manifest_path);
            continue;
        }
        let _ = fs::create_dir_all(&build_dir);
        let mut manifest = VerifiedDepManifest {
            pkg_name: pkg.name.clone(),
            toolchain: cfg.toolchain.clone(),
            lean_githash: cfg.lean_githash.clone(),
            pkg_config_digest: pkg.config_digest.clone(),
            lake_inputs_digest: expected_lake_inputs.clone(),
            workspace_config_digest: cfg.canonical_config_digest.clone(),
            allowed_axioms: allowed_axioms.clone(),
            kernel_policy_digest: kernel_policy_digest.clone(),
            modules: BTreeMap::new(),
            cfg: None,
            dep_import_memo: DepImportMemo::default(),
        };
        for (rel_src, entry) in entries {
            manifest.modules.insert(rel_src, entry);
            report.entries_written += 1;
        }
        let json_bytes = serde_json::to_vec(&manifest)?;
        let tmp_path = build_dir.join(format!(
            ".turbo_verified_sources.json.tmp.{}.{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        {
            use std::io::Write;
            let mut f = create_fresh_file(&tmp_path)?;
            f.write_all(&json_bytes)?;
            f.sync_all()?;
        }
        fs::rename(&tmp_path, &manifest_path)?;
        report.packages_updated += 1;
    }

    report.elapsed_ms = t0.elapsed().as_millis();
    Ok(report)
}

/// Orchestrate native Lean module compilation across the resolved DAG without invoking `lake build`.
/// Uses per-module CAS (`module_unit`), bounded worker parallelism (`jobs`), temporary output
/// directories, and atomic publication.
#[allow(clippy::too_many_arguments)]
pub fn build_project_modules_native(
    store: &mut TurboStore,
    project_dir: &Path,
    targets: &[String],
    trust_domain: &str,
    pin_level: i64,
    is_untrusted: bool,
    json_output: bool,
    file_hashes_opt: Option<&BTreeMap<String, String>>,
) -> Result<NativeBuildReport> {
    build_project_modules_native_with_audit(
        store,
        project_dir,
        targets,
        trust_domain,
        pin_level,
        is_untrusted,
        json_output,
        file_hashes_opt,
        true,
    )
}

thread_local! {
    static ON_MODULE_ACCEPTED: std::cell::RefCell<Option<std::sync::Arc<dyn Fn(&str) + Send + Sync>>> =
        std::cell::RefCell::new(None);
}

/// RAII guard restoring the previous thread-local `ON_MODULE_ACCEPTED` callback on drop.
/// Marked `!Send` via `PhantomData<Rc<()>>` so it is always dropped on the installing thread.
pub(crate) struct ModuleAcceptedHookGuard {
    prev: Option<std::sync::Arc<dyn Fn(&str) + Send + Sync>>,
    _not_send: std::marker::PhantomData<std::rc::Rc<()>>,
}

impl Drop for ModuleAcceptedHookGuard {
    fn drop(&mut self) {
        let prev = self.prev.take();
        ON_MODULE_ACCEPTED.with(|cell| {
            *cell.borrow_mut() = prev;
        });
    }
}

/// V3-LINK-OVERLAP: install a scoped callback invoked on the scheduler thread as soon as each
/// module (and its native artifacts, if any) has been accepted and materialized on disk.
pub(crate) fn install_module_accepted_hook(
    cb: std::sync::Arc<dyn Fn(&str) + Send + Sync>,
) -> ModuleAcceptedHookGuard {
    let prev = ON_MODULE_ACCEPTED.with(|cell| cell.borrow_mut().replace(cb));
    ModuleAcceptedHookGuard { prev, _not_send: std::marker::PhantomData }
}

thread_local! { static ADOPT_ONLY_MODE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) }; }
pub(crate) struct AdoptOnlyGuard(bool);
impl Drop for AdoptOnlyGuard { fn drop(&mut self) { ADOPT_ONLY_MODE.with(|c| c.set(self.0)); } }
pub(crate) fn enter_adopt_only_mode(enabled: bool) -> AdoptOnlyGuard { AdoptOnlyGuard(ADOPT_ONLY_MODE.with(|c| c.replace(enabled))) }
fn adopt_only_enabled() -> bool { ADOPT_ONLY_MODE.with(|c| c.get()) }

fn notify_module_accepted(mod_name: &str) {
    let cb = ON_MODULE_ACCEPTED.with(|cell| cell.borrow().clone());
    if let Some(cb) = cb {
        cb(mod_name);
    }
}

#[allow(clippy::too_many_arguments)]
pub fn build_project_modules_native_with_audit(
    store: &mut TurboStore,
    project_dir: &Path,
    targets: &[String],
    trust_domain: &str,
    pin_level: i64,
    is_untrusted: bool,
    json_output: bool,
    file_hashes_opt: Option<&BTreeMap<String, String>>,
    kernel_audit: bool,
) -> Result<NativeBuildReport> {
    build_project_modules_native_with_audit_and_dag(
        store,
        project_dir,
        targets,
        trust_domain,
        pin_level,
        is_untrusted,
        json_output,
        file_hashes_opt,
        kernel_audit,
        None,
    )
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn build_project_modules_native_with_audit_and_dag(
    store: &mut TurboStore,
    project_dir: &Path,
    targets: &[String],
    trust_domain: &str,
    pin_level: i64,
    is_untrusted: bool,
    json_output: bool,
    file_hashes_opt: Option<&BTreeMap<String, String>>,
    kernel_audit: bool,
    precomputed_dag: Option<(ProjectConfig, ModuleDag)>,
) -> Result<NativeBuildReport> {
    build_project_modules_native_with_audit_dag_and_clean(
        store, project_dir, targets, trust_domain, pin_level, is_untrusted, json_output, file_hashes_opt, kernel_audit, precomputed_dag, None,
    )
}

pub(crate) struct VerifiedCleanMods { pub(crate) mods: HashSet<String>, pub(crate) revalidate: Box<dyn Fn() -> bool + Send + Sync> }

#[allow(clippy::too_many_arguments)]
pub(crate) fn build_project_modules_native_with_audit_dag_and_clean(
    store: &mut TurboStore,
    project_dir: &Path,
    targets: &[String],
    trust_domain: &str,
    pin_level: i64,
    is_untrusted: bool,
    json_output: bool,
    file_hashes_opt: Option<&BTreeMap<String, String>>,
    kernel_audit: bool,
    precomputed_dag: Option<(ProjectConfig, ModuleDag)>,
    verified_clean_mods: Option<VerifiedCleanMods>,
) -> Result<NativeBuildReport> {
    // `W2-FSYNC-BATCH`: one build-local batch collects publish/CAS directory barriers from the
    // scheduler and every worker thread it spawns, deduped and flushed once here (fail-closed)
    // instead of once per published file. On an early build error the scope's drop flushes
    // best-effort, so no deferred barrier is stranded.
    let batch_scope = crate::db::DirSyncBatchScope::new();
    let _local_policy_hash_memo = LocalPolicyHashMemoGuard::enter();
    let _dep_vis_spec_memo = DepVisSpecMemoGuard::enter();
    build_project_modules_native_inner(
        store,
        project_dir,
        targets,
        trust_domain,
        pin_level,
        is_untrusted,
        json_output,
        file_hashes_opt,
        true,
        false,
        kernel_audit,
        precomputed_dag,
        verified_clean_mods,
    )
    .and_then(|report| batch_scope.finish().map(|()| report))
}

pub(crate) struct NativeBuildHeartbeatCounters {
    pub(crate) compiled: std::sync::Arc<std::sync::atomic::AtomicUsize>,
    pub(crate) cached: std::sync::Arc<std::sync::atomic::AtomicUsize>,
    pub(crate) total: usize,
    pub(crate) tainted: usize,
}

/// Join-on-drop RAII guard for periodic native build progress heartbeats.
///
/// Dropping the guard signals the condvar and joins the heartbeat thread immediately so no
/// orphan thread can outlive the native build scheduler.
pub(crate) struct NativeBuildHeartbeatGuard {
    stop_state: std::sync::Arc<(std::sync::Mutex<bool>, std::sync::Condvar)>,
    handle: Option<std::thread::JoinHandle<()>>,
}

impl NativeBuildHeartbeatGuard {
    pub(crate) fn spawn_stderr(
        interval: std::time::Duration,
        counters: NativeBuildHeartbeatCounters,
    ) -> Self {
        Self::spawn_with_sink(interval, counters, |line| {
            eprintln!("{line}");
        })
    }

    pub(crate) fn spawn_with_sink<F>(
        interval: std::time::Duration,
        counters: NativeBuildHeartbeatCounters,
        mut emit: F,
    ) -> Self
    where
        F: FnMut(String) + Send + 'static,
    {
        let stop_state = std::sync::Arc::new((
            std::sync::Mutex::new(false),
            std::sync::Condvar::new(),
        ));
        let thread_stop = std::sync::Arc::clone(&stop_state);
        let started = std::time::Instant::now();
        let handle = std::thread::Builder::new()
            .name("turbo-lean-heartbeat".to_string())
            .spawn(move || {
                let (lock, cv) = &*thread_stop;
                let mut stopped = lock.lock().unwrap_or_else(|e| e.into_inner());
                let mut next_tick = std::time::Instant::now() + interval;
                loop {
                    if *stopped {
                        break;
                    }
                    let now = std::time::Instant::now();
                    if now < next_tick {
                        let wait_for = next_tick.saturating_duration_since(now);
                        let (guard, _) = cv
                            .wait_timeout(stopped, wait_for)
                            .unwrap_or_else(|e| e.into_inner());
                        stopped = guard;
                        continue;
                    }
                    let compiled = counters.compiled.load(Ordering::Relaxed);
                    let cached = counters.cached.load(Ordering::Relaxed);
                    let elapsed_s = started.elapsed().as_secs();
                    emit(format!(
                        "[turbo-lean] native_build_progress: compiled={}/{}, cached={}, tainted={}, elapsed_s={}",
                        compiled, counters.total, cached, counters.tainted, elapsed_s
                    ));
                    next_tick = std::time::Instant::now() + interval;
                }
            })
            .ok();
        Self { stop_state, handle }
    }
}

impl Drop for NativeBuildHeartbeatGuard {
    fn drop(&mut self) {
        let (lock, cv) = &*self.stop_state;
        {
            let mut stopped = lock.lock().unwrap_or_else(|e| e.into_inner());
            *stopped = true;
            cv.notify_all();
        }
        if let Some(handle) = self.handle.take() {
            let _ = handle.join();
        }
    }
}

// ─── W2-RSS: calibrated resource-aware compile admission ────────────────────────────────
/// Estimated private (anonymous) peak RSS (MiB) of a compile worker on an unseen module: the
/// measured cross-cone median (~450-512 MiB), not a fixed 4 GiB per-module guess that stalls
/// an 8 GiB host at 1-2 workers while risking OOM on heavy modules.
const W2_RSS_UNKNOWN_MODULE_ESTIMATE_MB: u64 = 512;
/// `some avg10` (percent) of `/proc/pressure/memory` at or above which further compile
/// dispatches are deferred while at least one worker is active (`TURBO_LEAN_RSS_PSI_VETO_AVG10`).
const W2_RSS_PSI_VETO_AVG10: f32 = 25.0;

/// W2-PARALLEL-RESTORE: restore/finalize wave fan-out (`TURBO_LEAN_PARALLEL_RESTORE`, default
/// on; `=0` restores the exact pre-W2 serial restore + finalize behavior for A/B benchmarking).
fn w2_parallel_restore_enabled() -> bool {
    !matches!(
        crate::shm_cache::parse_relaxed_bool(
            &std::env::var("TURBO_LEAN_PARALLEL_RESTORE").unwrap_or_default(),
        ),
        Some(false)
    )
}

/// R-16 page-cache headroom: the share of the effective memory budget compile workers may
/// reserve as private anonymous memory; the rest stays page cache for the shared, mmapped
/// `.olean` closure they all read (mirrors `replay_anon_budget_pct`;
/// `TURBO_LEAN_COMPILE_ANON_BUDGET_PCT`). This is also the CoW-shared vs private accounting:
/// shared parent / file-backed pages are charged once to the headroom, never per worker.
fn w2_rss_anon_budget_mb(effective_budget_mb: u64) -> u64 {
    if effective_budget_mb == 0 { return 0; }
    let pct = std::env::var("TURBO_LEAN_COMPILE_ANON_BUDGET_PCT").ok().and_then(|s| s.trim().parse::<u64>().ok()).filter(|&p| (1..=100).contains(&p)).unwrap_or(50);
    (effective_budget_mb.saturating_mul(pct) / 100).max(1)
}

fn w2_rss_psi_veto_avg10() -> f32 { std::env::var("TURBO_LEAN_RSS_PSI_VETO_AVG10").ok().and_then(|s| s.trim().parse::<f32>().ok()).filter(|v| v.is_finite() && *v >= 0.0).unwrap_or(W2_RSS_PSI_VETO_AVG10) }

/// W2-RSS P1#1: the explicit `--max-memory-mb` / `TURBO_LEAN_MAX_MEMORY_MB` budget and the
/// cgroup-derived cap intersect via `min` — an explicit budget larger than the cgroup limit
/// must not override it (OOM), and a smaller explicit budget still tightens the cgroup cap.
fn w2_rss_intersect_budgets(e: Option<u64>, c: Option<u64>) -> Option<u64> {
    match (e, c) { (Some(e), Some(c)) => Some(e.min(c)), (Some(e), None) => Some(e), (None, Some(c)) => Some(c), (None, None) => None }
}

/// Astra fix 1: BOTH explicit budget env vars are honored — the tighter of
/// `TURBO_LEAN_MEM_BUDGET_MB` and `TURBO_LEAN_MAX_MEMORY_MB` (a budget supplied only via
/// `TURBO_LEAN_MEM_BUDGET_MB` must constrain admission just like `TURBO_LEAN_MAX_MEMORY_MB`).
fn w2_rss_explicit_budget_mb() -> Option<u64> {
    let parse = |k: &str| std::env::var(k).ok().and_then(|s| s.trim().parse::<u64>().ok()).filter(|&mb| mb > 0);
    w2_rss_intersect_budgets(parse("TURBO_LEAN_MEM_BUDGET_MB"), parse("TURBO_LEAN_MAX_MEMORY_MB"))
}

/// Live memory signal for the admission check: the cgroup `memory.current` of this process'
/// cgroup when readable, else this process' own RSS (MiB); `None` when neither is measurable.
fn w2_rss_live_memory_mb() -> Option<u64> {
    crate::shm_cache::current_cgroup_memory_current_mb().or_else(|| { let mb = crate::zygote::measure_process_rss_mb(std::process::id()); (mb > 0).then_some(mb) })
}

/// Reservation ledger + online estimator for the W2-RSS compile admission.
#[derive(Debug, Default)]
struct RssAdmissionState {
    /// Non-compile resident baseline (scheduler + everything else), MiB, sampled pre-build.
    baseline_mb: u64,
    /// In-flight reservations: `(module, epoch)` -> (private-anon estimate MiB, estimate came
    /// from a historical peak-RSS receipt rather than the unknown-module estimator). Keyed by
    /// generation so a stale-epoch completion can never clobber a newer epoch's reservation.
    reserved: HashMap<(String, u64), (u64, bool)>,
    /// Online calibration of the unknown estimate: (sum MiB, count) of measured peak RSS of
    /// modules that finished without a historical receipt, so the estimate tracks this
    /// build's measured median instead of a fixed universal constant.
    online: (u64, u64),
}

impl RssAdmissionState {
    fn new(baseline_mb: u64) -> Self { Self { baseline_mb, ..Default::default() } }

    /// Calibrated estimate (MiB) for a module with no historical peak-RSS receipt: the
    /// measured median (online mean once this build has measured unknowns), scaled modestly
    /// by source size (+2 MiB per MiB) and direct-import count (+8 MiB each), at most 2x the
    /// calibrated base.
    fn unknown_estimate_mb(&self, src_bytes: u64, direct_imports: usize) -> u64 {
        let base = if self.online.1 > 0 { (self.online.0 + self.online.1 / 2) / self.online.1 } else { W2_RSS_UNKNOWN_MODULE_ESTIMATE_MB };
        base.saturating_add((src_bytes / (1024 * 1024)).saturating_mul(2)).saturating_add((direct_imports.min(64) as u64).saturating_mul(8)).min(base.saturating_mul(2))
    }

    /// Estimate (MiB) for dispatching `mod_name`: the historical measured peak when known,
    /// else the calibrated unknown estimate from the module's source and import shape.
    fn module_estimate_mb(&self, historical_mb: Option<u64>, src_bytes: u64, direct_imports: usize) -> u64 { historical_mb.unwrap_or_else(|| self.unknown_estimate_mb(src_bytes, direct_imports)) }

    /// Sum of the outstanding in-flight reservation estimates (MiB).
    fn reserved_total_mb(&self) -> u64 { self.reserved.values().map(|(est, _)| *est).sum() }

    /// Predicted peak private-anon usage of the live compile set: the in-flight reservations,
    /// unless the live signal already shows the set holding more than reserved (estimates too
    /// low) — then the measured usage. Both exclude the non-compile baseline.
    fn committed_mb(&self, live_mb: Option<u64>) -> u64 { self.reserved_total_mb().max(live_mb.map_or(0, |live| live.saturating_sub(self.baseline_mb))) }

    /// Admission decision for one more compile job. The first job (`active_compiles == 0`) is
    /// ALWAYS admitted — zero deadlock, guaranteed forward progress. Otherwise defers on the
    /// PSI pressure veto, on absolute cgroup capacity below the next estimate (pre-existing
    /// cgroup pressure must never be hidden by the baseline subtraction), or when the
    /// reservation budget cannot hold the next estimate; with no budget known (D1: unbounded
    /// hosts stay unbounded) the PSI and cgroup-capacity vetoes are the only gates.
    fn admit(&self, active_compiles: usize, next_est_mb: u64, live_mb: Option<u64>, psi_some_avg10: Option<f32>, anon_budget_mb: Option<u64>, cgroup_remaining_mb: Option<u64>) -> bool {
        if active_compiles == 0 { return true; }
        if psi_some_avg10.is_some_and(|psi| psi >= w2_rss_psi_veto_avg10()) { return false; }
        // Astra fix 3 (v3): charge FULL outstanding reservations against live cgroup headroom —
        // unattributed memory growth (`live_mb - baseline_mb`) may come from unrelated processes
        // or sibling cgroup activity rather than our reserved workers, so subtracting it would
        // oversubscribe the remaining window. Zero-active forward progress (`active_compiles == 0`)
        // above still guarantees no deadlock even when remaining headroom is tight.
        if let Some(remaining) = cgroup_remaining_mb {
            if self.reserved_total_mb().saturating_add(next_est_mb) > remaining { return false; }
        }
        match anon_budget_mb { None => true, Some(budget) => self.committed_mb(live_mb).saturating_add(next_est_mb) <= budget }
    }

    fn admit_machine_wide(
        &self, active_compiles: usize, next_est_mb: u64, live_mb: Option<u64>, psi_some_avg10: Option<f32>,
        anon_budget_mb: Option<u64>, cgroup_remaining_mb: Option<u64>, peer_reserved_mb: u64, host_avail_mb: Option<u64>,
    ) -> bool {
        if active_compiles == 0 { return true; }
        if !self.admit(active_compiles, next_est_mb, live_mb, psi_some_avg10, anon_budget_mb, cgroup_remaining_mb) { return false; }
        let machine_res = self.reserved_total_mb().saturating_add(peer_reserved_mb).saturating_add(next_est_mb);
        if cgroup_remaining_mb.is_some_and(|rem| machine_res > rem) { return false; }
        match (anon_budget_mb, host_avail_mb) {
            (Some(budget), _) => self.committed_mb(live_mb).saturating_add(peer_reserved_mb).saturating_add(next_est_mb) <= budget,
            (None, Some(avail_mb)) => machine_res <= w2_rss_anon_budget_mb(avail_mb),
            (None, None) => true,
        }
    }

    fn reserve(&mut self, mod_name: &str, epoch: u64, est_mb: u64, from_history: bool) { self.reserved.insert((mod_name.to_string(), epoch), (est_mb, from_history)); }

    fn drain_queued_compiles<T, U>(&mut self, q: &mut VecDeque<(String, String, u64, usize, bool, T, U)>) -> usize {
        let n = q.len();
        for (m, _, ep, ..) in q.drain(..) { let _ = self.retire(&m, ep); }
        n
    }

    /// Unconditionally release the reservation of the finished generation `(mod_name, epoch)`;
    /// returns `Some(estimate_came_from_history)` when a matching reservation existed, `None`
    /// for a stale or duplicate completion — which can then neither release nor clobber a
    /// newer generation's reservation (P1#3).
    fn retire(&mut self, mod_name: &str, epoch: u64) -> Option<bool> {
        self.reserved.remove(&(mod_name.to_string(), epoch)).map(|(_, h)| h)
    }

    /// Fold one measured peak (MiB) into the online unknown-class estimator (P2#2: separate
    /// from [`RssAdmissionState::retire`]; the call site gates this on `res.is_ok() &&
    /// !fatal && epoch_matches && had_reservation`). Historical-receipt modules (`from_history`)
    /// never feed it — their peak is module-specific, not unknown-class.
    fn record_measured_peak(&mut self, peak_mb: u64, from_history: bool) {
        if peak_mb > 0 && !from_history { self.online.0 = self.online.0.saturating_add(peak_mb); self.online.1 = self.online.1.saturating_add(1); }
    }

    /// Astra fix 4: fold ONE compile completion into the admission state. The reservation is
    /// retired unconditionally (a rolled-back generation must still release its budget), then
    /// the peak is folded into calibration ONLY when the completion is successful and
    /// EPOCH-CURRENT — a rolled-back generation finishing successfully must never contaminate
    /// the online estimator. Returns the measured peak (KiB) to persist as the advisory
    /// historical receipt, if any (same epoch-validity gate).
    fn complete_result(&mut self, mod_name: &str, epoch: u64, epoch_current: bool, res_ok: bool, peak_rss_kib: Option<u64>) -> Option<u64> {
        let retired = self.retire(mod_name, epoch);
        if res_ok && epoch_current && retired.is_some() { return peak_rss_kib.map(|kib| { self.record_measured_peak(kib / 1024, retired != Some(false)); kib }); }
        None
    }
}

/// W2-RSS P1#2: run one dequeued compile job; a worker panic becomes exactly ONE failed
/// completion result — the caller below sends `res: Err("compile worker panicked")` (with no
/// peak sample) instead of the event being lost, so `in_flight_compiles` and the module's RSS
/// reservation are always released and the scheduler can never deadlock.
fn w2_rss_catch_job_panic<T>(body: impl FnOnce() -> T) -> Result<T, anyhow::Error> { std::panic::catch_unwind(std::panic::AssertUnwindSafe(body)).map_err(|_| anyhow::anyhow!("compile worker panicked")) }

#[allow(clippy::too_many_arguments)]
pub(crate) fn build_project_modules_native_with_options(
    store: &mut TurboStore,
    project_dir: &Path,
    targets: &[String],
    trust_domain: &str,
    pin_level: i64,
    is_untrusted: bool,
    json_output: bool,
    file_hashes_opt: Option<&BTreeMap<String, String>>,
    emit_lake_sidecars: bool,
    allow_prebuilt_dep_pkgs: bool,
) -> Result<NativeBuildReport> {
    build_project_modules_native_inner(
        store,
        project_dir,
        targets,
        trust_domain,
        pin_level,
        is_untrusted,
        json_output,
        file_hashes_opt,
        emit_lake_sidecars,
        allow_prebuilt_dep_pkgs,
        true,
        None,
        None,
    )
}

#[allow(clippy::too_many_arguments)]
fn build_project_modules_native_inner(
    store: &mut TurboStore,
    project_dir: &Path,
    targets: &[String],
    trust_domain: &str,
    pin_level: i64,
    is_untrusted: bool,
    json_output: bool,
    _file_hashes_opt: Option<&BTreeMap<String, String>>,
    emit_lake_sidecars: bool,
    allow_prebuilt_dep_pkgs: bool,
    kernel_audit: bool,
    precomputed_dag: Option<(ProjectConfig, ModuleDag)>,
    verified_clean_mods: Option<VerifiedCleanMods>,
) -> Result<NativeBuildReport> {
    let kernel_audit = kernel_audit || is_untrusted;
    let slean_backend_active = super::active_slean_backend_bin()?.is_some();
    anyhow::ensure!(!slean_backend_active || !is_untrusted, "`--slean-backend` cannot be used in untrusted mode");
    validate_audit_domain(trust_domain, kernel_audit)?;
    if !kernel_audit {
        if slean_backend_active {
            anyhow::ensure!(
                trust_domain == super::SLEAN_UNTRUSTED_DOMAIN,
                "unaudited `--slean-backend` build must only use `slean_untrusted` CAS trust domain (got `{trust_domain}`)"
            );
        } else {
            anyhow::ensure!(
                trust_domain == "local_unaudited",
                "fast-local unaudited build must only use `local_unaudited` CAS trust domain (got `{trust_domain}`)"
            );
        }
    }
    let _untrusted_shm_guard = (is_untrusted || (slean_backend_active && !kernel_audit))
        .then(crate::shm_cache::enter_untrusted_shm_bypass);
    // Clear dependency setup-info memo at the start of each native build so long-lived
    // daemon/MCP processes never reuse stale setup metadata across dep updates or cone installs.
    if let Some(m) = EXT_MODULE_SETUP_INFO_MEMO.get() {
        if let Ok(mut g) = m.lock() {
            g.clear();
        }
    }
    let canon_dir = canonicalize_dir_cached(project_dir)
        .unwrap_or_else(|| project_dir.to_path_buf());
    let project_name = canon_dir
        .file_name()
        .map(|s| s.to_string_lossy().to_string())
        .unwrap_or_else(|| "lean-project".to_string());
    let preserve_project = crate::lake_build::worktree_auto_link_disabled(&canon_dir);
    let profile_phases = std::env::var("TURBO_LEAN_PROFILE_PHASES")
        .ok()
        .is_some_and(|v| matches!(v.trim(), "1" | "true" | "yes"));
    let t_total = std::time::Instant::now();
    let t_cfg = std::time::Instant::now();
    let (cfg, cfg_ms, dag, dag_ms) = match precomputed_dag {
        Some((pre_cfg, pre_dag)) if !allow_prebuilt_dep_pkgs && pre_cfg.is_untrusted == is_untrusted => {
            (pre_cfg, 0u128, pre_dag, 0u128)
        }
        _ => {
            let cfg = resolve_project_config_with_trust(&canon_dir, is_untrusted)?;
            let cfg_ms = t_cfg.elapsed().as_millis();
            let t_dag = std::time::Instant::now();
            let dag = if allow_prebuilt_dep_pkgs && !is_untrusted {
                build_module_dag_for_trusted_statement(&cfg, targets)?
            } else {
                build_module_dag_with_trust(&cfg, targets, is_untrusted)?
            };
            (cfg, cfg_ms, dag, t_dag.elapsed().as_millis())
        }
    };
    // W2-BUILD-ZYGOTE: select exact-header CoW groups up front (parents spawn lazily on first
    // dispatch; `None` = disabled or no eligible group — the stock path is used unchanged).
    // Disabled when `--slean-backend` is active so compilation actually runs `slean` (while
    // `--audit` replay still runs stock `cfg.lean_bin`).
    let build_zygote_pool = (!slean_backend_active)
        .then(|| BuildZygotePool::select(&cfg, &dag, &store.root))
        .flatten();
    if profile_phases {
        eprintln!(
            "[turbo-lean][profile] after_dag: cfg={}ms dag={}ms dag_nodes={}",
            cfg_ms,
            dag_ms,
            dag.nodes.len()
        );
    }
    validate_build_write_dirs(&cfg, &dag, &canon_dir, is_untrusted)?;
    crate::lake_build::validate_module_outputs(&cfg, &dag)?;
    let mut report = NativeBuildReport {
        modules_total: dag.nodes.len(),
        modules_compiled: 0,
        modules_cached: 0,
        modules_up_to_date_reused: 0, modules_dirty_cone_fastforwarded: 0,
        waves_count: dag.waves.len(),
        config_digest: cfg.canonical_config_digest.clone(),
        compiled_modules: Vec::new(),
        cached_modules: Vec::new(),
        cone_source_paths: dag.nodes.values().map(|n| n.src_path.clone()).collect(),
        bwrap_used: false,
        modules_outside_publication_gate: Vec::new(),
        transitive_csimp_posture_digest: None,
        rbe_remote_hits: 0,
        rbe_local_fallbacks: 0,
        staged_target_paths: Vec::new(),
        root_modules: dag
            .nodes
            .values()
            .filter(|n| n.is_root_pkg)
            .map(|n| (n.module_name.clone(), n.olean_path.clone()))
            .collect(),
        has_never_cache_modules: false,
        has_include_str_modules: false,
        noop_artifact_paths: Vec::new(),
    };
    // W1.5-WARM-A census: one record per scheduled module from DAG classification onward, keeping
    // sorted predecessor/root module IDs for DAG and external edges.
    if let Some(census_run) = census_begin_run() {
        for node in dag.nodes.values() {
            census_update(&node.module_name, serde_json::json!({
                "v": 1, "run": census_run, "package": node.pkg_name, "target": node.target_name, "module": node.module_name,
                "mode": if kernel_audit { "kernel_replay" } else { "fast_local" }, "domain": trust_domain, "source_digest": node.src_blake3,
                "parents": node.direct_dag_deps.iter().collect::<std::collections::BTreeSet<_>>(),
                "roots": node.external_olean_deps.iter().map(|(m, _)| m).collect::<std::collections::BTreeSet<_>>(),
            }));
        }
    }
    if dag.nodes.is_empty() {
        return Ok(report);
    }
    // Opted-out packages must not acquire new build directories either.
    for pkg in std::iter::once(&cfg.root_pkg).chain(&cfg.dep_pkgs) {
        if !preserve_project && !package_is_read_only(&canon_dir, &pkg.pkg_root) {
            fs::create_dir_all(pkg.build_root().join(&pkg.lean_lib_dir))?;
            fs::create_dir_all(pkg.build_root().join(&pkg.native_lib_dir))?;
            fs::create_dir_all(pkg.build_root().join(&pkg.ir_dir))?;
        }
    }
    let (lean_path_env, ld_library_path_env) = build_lean_search_path(&cfg, is_untrusted);
    let bwrap_bin = if is_untrusted {
        probe_bwrap_sandbox(&canon_dir)
    } else {
        None
    };
    if is_untrusted {
        if bwrap_bin.is_none() {
            anyhow::bail!(
                "Untrusted module verification requires a working bubblewrap (`bwrap`) sandbox: fail-closed sandbox gate"
            );
        }
        report.bwrap_used = true;
    } else {
        report.bwrap_used = bwrap_bin.is_some();
    }
    let base_jobs = std::env::var("TURBO_LEAN_JOBS")
        .ok()
        .and_then(|s| s.parse::<usize>().ok())
        .filter(|&n| n > 0)
        .unwrap_or_else(|| {
            std::thread::available_parallelism()
                .map(|n| n.get())
                .unwrap_or(4)
        });
    let max_jobs = if is_untrusted {
        base_jobs.min(2)
    } else {
        base_jobs
    };
    // Map from module_name -> full olean artifact set digest (for freshness & post-audit checks)
    let mut olean_digests: HashMap<String, String> = HashMap::new();
    // Map from module_name -> 3-tier artifact digests (for visibility-aware Module CAS keys)
    let mut tier_digests: HashMap<String, ModuleArtifactTierDigests> = HashMap::new();
    // Pre-compute digests for external `.olean` dependencies (only populated when `!is_untrusted`)
    // and ensure every external `.olean` carries kernel-replay authority in `TurboStore` DB
    // (`.turbo_verified_sources.json` is freshness-only and never grants replay authority).
    let mut unverified_external_deps: BTreeSet<String> = if kernel_audit {
        dag.nodes
            .values()
            .flat_map(|n| n.prebuilt_olean_deps.iter().cloned())
            .collect()
    } else {
        BTreeSet::new()
    };
    let t_ext = std::time::Instant::now();
    let mut unique_ext_paths: Vec<(String, PathBuf)> = Vec::new();
    let mut seen_ext_mods: HashSet<String> = HashSet::new();
    for node in dag.nodes.values() {
        for (ext_mod, ext_path) in &node.external_olean_deps {
            if seen_ext_mods.insert(ext_mod.clone()) {
                unique_ext_paths.push((ext_mod.clone(), ext_path.clone()));
            }
        }
    }
    let allowed_axioms = crate::splitter::allowed_axioms();
    let ext_needs_audit = verify_external_deps_hygiene_and_digests(&cfg, &canon_dir, &unique_ext_paths, &allowed_axioms, preserve_project, max_jobs, &mut olean_digests, &mut tier_digests)?;
    let mut replay_batch = ReplayLookupBatchCache::new(store, &cfg, &lean_path_env);
    let mut checked_ext_replay: HashSet<(String, PathBuf)> = HashSet::new();
    let mut unverified_external_audit_deps: HashSet<String> = HashSet::new();
    // The scheduler accepts a module only through `verify_fast_store_authority`, which re-checks
    // its closure in full, so closure queries may reuse entries verified earlier in the build.
    replay_batch.set_reuse_verified_closures(true);
    // One read-only pass over the external dependency cone, with no artifact written in between
    // (as in `ensure_imported_oleans_replayed_with_roots_and_axioms`): each module is resolved and
    // digested once instead of once per closure that reaches it.
    if kernel_audit {
        replay_batch.set_batch_read_only(true);
        for node in dag.nodes.values() {
            for (ext_mod, ext_path) in &node.external_olean_deps {
                if checked_ext_replay.insert((ext_mod.clone(), ext_path.clone())) {
                    if ext_needs_audit.contains(ext_mod)
                        || crate::splitter::module_has_allowed_ffi(ext_mod)
                    {
                        unverified_external_deps.remove(ext_mod);
                        if !replay_batch
                            .is_audited_in_store(store, &cfg, &lean_path_env, ext_mod, ext_path)
                        {
                            unverified_external_audit_deps.insert(ext_mod.clone());
                        }
                    } else if !replay_batch
                        .is_replayed_in_store(store, &cfg, &lean_path_env, ext_mod, ext_path)
                    {
                        unverified_external_deps.insert(ext_mod.clone());
                    }
                }
            }
        }
        replay_batch.set_batch_read_only(false);
    }
    let ext_digests_ms = t_ext.elapsed().as_millis();
    let t_ext_replay = std::time::Instant::now();
    // Collect cached external `.olean` `@[csimp]` posture from `TurboStore`, and identify any
    // external modules whose compiled `@[csimp]` posture is not yet cached.
    let mut initial_ext_csimp_obs: BTreeMap<String, crate::kernel::CompiledModuleCsimpObservation> = BTreeMap::new();
    let mut uncached_ext_csimp_mods: BTreeSet<String> = BTreeSet::new();
    {
        let ext_ck_pairs: Vec<(&str, String)> = unique_ext_paths.iter().filter_map(|(m, _)| olean_digests.get(m).map(|dig| (m.as_str(), crate::zygote::csimp_observation_cache_action_key(dig)))).collect();
        let ck_refs: Vec<&str> = ext_ck_pairs.iter().map(|(_, ck)| ck.as_str()).collect();
        let batch_raw = store.get_cached_actions_batch_raw(&ck_refs, trust_domain).unwrap_or_default();
        let mut ext_def_hits: Vec<String> = Vec::new();
        let mut consumed: Vec<(&str, bool)> = Vec::new();
        let ck_by_mod: HashMap<&str, &str> = ext_ck_pairs.iter().map(|(m, ck)| (*m, ck.as_str())).collect();
        for (ext_mod, _) in &unique_ext_paths {
            let cached = ck_by_mod.get(ext_mod.as_str()).and_then(|&ck| {
                let (outs, nt) = batch_raw.get(ck)?;
                let obs = crate::zygote::read_cached_csimp_posture_blob(store, outs).ok().flatten()?;
                consumed.push((ck, *nt)); Some(obs)
            });
            if let Some(obs) = cached { initial_ext_csimp_obs.insert(ext_mod.clone(), obs); }
            else if kernel_audit { uncached_ext_csimp_mods.insert(ext_mod.clone()); }
        }
        if !consumed.is_empty() { store.record_cached_action_hits(consumed, &mut ext_def_hits); store.flush_deferred_action_hits(&mut ext_def_hits); }
    }
    let unverified_ext_count = unverified_external_deps.len() + unverified_external_audit_deps.len();
    let need_ext_csimp_dump =
        kernel_audit && !uncached_ext_csimp_mods.is_empty() && cfg.lean_bin.is_file();
    // Pre-warm the Zygote kernel-reader binary synchronously ONLY when external `.olean` replay
    // or uncached external `.olean` csimp observation needs it immediately; otherwise bootstrap it
    // lazily on the single audit worker thread as soon as the first compile is dispatched.
    let zygote_prewarmed = if unverified_ext_count > 0 || need_ext_csimp_dump {
        crate::zygote::ensure_zygote_binary_at(
            &store.root,
            &cfg.lean_bin,
            &crate::zygote::build_auditor_bootstrap_env(&cfg),
        )?;
        true
    } else {
        false
    };

    let dump_ext_csimp_observations = |target_store: &mut TurboStore,
                                       ext_mods: &[String]|
     -> Result<BTreeMap<String, crate::kernel::CompiledModuleCsimpObservation>> {
        if ext_mods.is_empty() || !cfg.lean_bin.is_file() {
            return Ok(BTreeMap::new());
        }
        let snap = crate::zygote::materialize_bound_audit_closure(&cfg, ext_mods, &lean_path_env)?;
        let (snap_lp, _) =
            crate::zygote::ensure_bound_audit_closure(&snap, "ext_csimp_dump_before")?;
        let pinned_fd = crate::zygote::snapshot_pinned_dir_raw_fd(&snap);
        let reply = crate::zygote::dump_module_csimp_with_zygote(
            &target_store.root,
            &cfg,
            ext_mods,
            &snap_lp,
            &[],
            false,
            pinned_fd,
        )?;
        let _ = crate::zygote::ensure_bound_audit_closure(&snap, "ext_csimp_dump_after")?;
        let parsed = crate::zygote::parse_dump_module_csimp_reply(&reply)?;
        let mut out = BTreeMap::new();
        for (m, (obs, raw)) in parsed {
            if let Some(dig) = crate::zygote::snapshot_module_artifact_set_digest(&snap, &m) {
                let _ = crate::zygote::store_compiled_module_csimp_observation(
                    target_store,
                    &cfg.toolchain,
                    &dig,
                    &obs.imports,
                    &raw,
                    trust_domain,
                );
            }
            out.insert(m, obs);
        }
        Ok(out)
    };

    let (mut in_degree, dependents) = compute_dag_schedule_edges(&dag.nodes, &dag.shared_libs);
    // Compute the exact subset of DAG nodes whose transitive closure touches any unverified
    // external `.olean`. Modules outside `ext_blocked_mods` can start compiling immediately
    // while background external kernel replay runs concurrently.
    let mut ext_blocked_mods: HashSet<String> = HashSet::new();
    if unverified_ext_count > 0 {
        let mut q: VecDeque<String> = VecDeque::new();
        for (mod_name, node) in &dag.nodes {
            let touches_unverified = node.prebuilt_olean_deps.iter().any(|m| {
                unverified_external_deps.contains(m) || unverified_external_audit_deps.contains(m)
            }) || node.external_olean_deps.iter().any(|(m, _)| {
                unverified_external_deps.contains(m) || unverified_external_audit_deps.contains(m)
            });
            if touches_unverified && ext_blocked_mods.insert(mod_name.clone()) {
                q.push_back(mod_name.clone());
            }
        }
        while let Some(cur) = q.pop_front() {
            if let Some(deps) = dependents.get(&cur) {
                for child in deps {
                    if ext_blocked_mods.insert(child.clone()) {
                        q.push_back(child.clone());
                    }
                }
            }
        }
    }
    let overlap_ext_replay = unverified_ext_count > 0 && ext_blocked_mods.len() < dag.nodes.len();
    let mut deferred_ext_replay: Option<(Vec<String>, Vec<String>, Vec<String>)> = None;
    let mut ext_replay_ms: u128 = 0;
    if unverified_ext_count > 0 {
        let audit_vec: Vec<String> = unverified_external_audit_deps.into_iter().collect();
        let replay_vec: Vec<String> = unverified_external_deps.into_iter().collect();
        let mut dump_mods: BTreeSet<String> = uncached_ext_csimp_mods.clone();
        dump_mods.extend(audit_vec.iter().cloned());
        dump_mods.extend(replay_vec.iter().cloned());
        let dump_vec: Vec<String> = dump_mods.into_iter().collect();
        if overlap_ext_replay {
            eprintln!(
                "[turbo-lean] ext_replay_start (overlapped): unverified_ext={} blocked_mods={}/{}",
                unverified_ext_count,
                ext_blocked_mods.len(),
                dag.nodes.len()
            );
            deferred_ext_replay = Some((audit_vec, replay_vec, dump_vec));
        } else {
            eprintln!(
                "[turbo-lean] ext_replay_start: unverified_ext={}",
                unverified_ext_count
            );
            let ext_replay_res = if !audit_vec.is_empty() {
                crate::zygote::replay_and_audit_modules_with_zygote_snapshot(
                    store,
                    &cfg,
                    &audit_vec,
                    &replay_vec,
                    &lean_path_env,
                    None,
                )
                .map(|_| ())
                .context("External dependency `.olean` failed independent kernel replay/audit")
            } else {
                crate::zygote::kernel_replay_modules_with_zygote(
                    store,
                    &cfg,
                    &replay_vec,
                    &lean_path_env,
                )
                .context("External dependency `.olean` failed independent kernel replay")
            };
            eprintln!(
                "[turbo-lean] ext_replay_done: elapsed_s={:.1}",
                t_ext_replay.elapsed().as_secs_f64()
            );
            ext_replay_res?;
            for (m, obs) in dump_ext_csimp_observations(store, &dump_vec)? {
                initial_ext_csimp_obs.insert(m, obs);
            }
            ext_blocked_mods.clear();
            ext_replay_ms = t_ext_replay.elapsed().as_millis();
        }
    } else if need_ext_csimp_dump {
        let dump_vec: Vec<String> = uncached_ext_csimp_mods.into_iter().collect();
        if let Ok(ext_obs) = dump_ext_csimp_observations(store, &dump_vec) {
            for (m, obs) in ext_obs {
                initial_ext_csimp_obs.insert(m, obs);
            }
        }
    }
    if profile_phases {
        eprintln!(
            "[turbo-lean][profile] after_ext: ext_digests={}ms unique_ext={} ext_replay={}ms(n={}, overlapped={})",
            ext_digests_ms,
            olean_digests.len(),
            ext_replay_ms,
            unverified_ext_count,
            overlap_ext_replay
        );
    }
    let mut spec_in_degree = in_degree.clone();
    let mut probe_olean_digests = olean_digests.clone();
    let mut probe_tier_digests = tier_digests.clone();
    let mut spec_unlocked: HashSet<String> = HashSet::new();
    let mut parked_for_compile: HashSet<String> = HashSet::new();
    let mut evaluated_mods: HashSet<String> = HashSet::new();
    let mut shared_lib_local_mods: HashSet<String> = HashSet::new();
    for s in &dag.shared_libs {
        for lm in &s.local_modules {
            shared_lib_local_mods.insert(lm.clone());
        }
    }
    // W1.5-WARM-B: exact 3-way eligibility. The excluded set is unchanged (every non-`Normal`
    // verdict was already excluded); `LocalOnly` verdicts additionally carry a reason mask and a
    // `local-policy-v1` identity for the wrapped key below. W1.5-WARM-C activates reuse: in
    // trusted-workspace fast-local builds an eligible `LocalOnly` module may look up, restore, and
    // publish the `local_unaudited` CAS under its wrapped key (never in audit/untrusted modes).
    let cache_eligibility = compute_cache_eligibility(&cfg, &dag, kernel_audit);
    report.has_never_cache_modules = cache_eligibility.values().any(|e| matches!(e, CacheEligibility::Never(_)));
    let mut fast_forwarded_clean: HashSet<String> = HashSet::new();
    if !kernel_audit && !is_untrusted && !preserve_project && trust_domain == "local_unaudited" && !report.has_never_cache_modules && !dag.nodes.values().any(|n| n.uses_include_str) {
        if let Some(clean_bundle) = verified_clean_mods {
            let cands: Vec<(&String, &Path)> = clean_bundle.mods.iter().filter_map(|m| dag.nodes.get(m).filter(|n| !package_is_read_only(&canon_dir, &n.pkg_root)).map(|n| (m, n.olean_path.as_path()))).collect();
            if !cands.is_empty() {
                let (workers, next_idx, shm_scope, cands_ref) = (max_jobs.min(8).min(cands.len()).max(1), std::sync::atomic::AtomicUsize::new(0), crate::shm_cache::ThreadShmScope::capture(), cands.as_slice());
                let td_vec: Vec<(String, Option<ModuleArtifactTierDigests>)> = std::thread::scope(|s| {
                    let handles: Vec<_> = (0..workers).map(|_| {
                        let (idx_ref, shm) = (&next_idx, shm_scope.clone());
                        s.spawn(move || {
                            let (_shm, mut out) = (shm.enter(), Vec::new());
                            loop { let i = idx_ref.fetch_add(1, Ordering::Relaxed); if i >= cands_ref.len() { break; } let (m, op) = cands_ref[i]; out.push((m.clone(), compute_module_artifact_tier_digests_parallel_safe(op, false).ok())); }
                            out
                        })
                    }).collect();
                    handles.into_iter().flat_map(|h| h.join().unwrap_or_default()).collect()
                });
                if td_vec.len() == cands.len() && td_vec.iter().all(|(_, td)| td.is_some()) && (clean_bundle.revalidate)() {
                    for (m, td_opt) in td_vec {
                        let td = td_opt.unwrap(); olean_digests.insert(m.clone(), td.full.clone()); probe_olean_digests.insert(m.clone(), td.full.clone());
                        tier_digests.insert(m.clone(), td.clone()); probe_tier_digests.insert(m.clone(), td); evaluated_mods.insert(m.clone()); fast_forwarded_clean.insert(m);
                    }
                    for m in &fast_forwarded_clean {
                        if let Some(children) = dependents.get(m) { for c in children { if let Some(d) = in_degree.get_mut(c) { *d = d.saturating_sub(1); } if let Some(sd) = spec_in_degree.get_mut(c) { *sd = sd.saturating_sub(1); } } }
                        if census_enabled() { census_update(m, serde_json::json!({ "outcome": "up_to_date", "published": false, "publish_reason": "dirty_cone_fastpath" })); }
                    }
                    report.modules_dirty_cone_fastforwarded += fast_forwarded_clean.len(); report.modules_up_to_date_reused += fast_forwarded_clean.len();
                }
            }
        }
    }
    let local_reuse = super::freshness::local_reuse_active(kernel_audit, trust_domain);
    let cache_eligibility_ref = &cache_eligibility;
    let cache_excluded_mods: HashSet<String> = cache_eligibility.iter()
        .filter(|(_, e)| !matches!(e, CacheEligibility::Normal)).map(|(m, _)| m.clone()).collect();
    let priorities = compute_module_priorities(
        store,
        &cfg,
        &dag,
        &cache_excluded_mods,
        &dependents,
        trust_domain,
        preserve_project,
        &tier_digests,
        &initial_ext_csimp_obs,
        (!fast_forwarded_clean.is_empty()).then_some(&fast_forwarded_clean),
    )?;
    if profile_phases {
        eprintln!(
            "[turbo-lean][profile] after_blevels: elapsed={}ms",
            t_total.elapsed().as_millis()
        );
    }

    enum PendingAuditOrigin {
        CasRestored {
            dig: String,
            mod_key: String,
            preserve_lake: bool,
            materialized_freshly: bool,
            allow_sidecar_shm: bool,
            trace_log: Vec<serde_json::Value>,
            csimp_obs: Option<crate::kernel::CompiledModuleCsimpObservation>,
            csimp_posture_key: Option<String>,
        },
        WarmAdopted {
            dig: String,
            mod_key: String,
        },
        Compiled {
            dig: String,
            mod_key: String,
            dur_ms: i64,
            stdout_str: String,
            /// W1.5-WARM-C: the pre-compile wrapped `local-policy-v1` pair, carried from the
            /// lookup-time collection so the write path can refuse publication when the identity
            /// re-collected after compilation wraps to a different key (input mutated mid-compile).
            local_pair: Option<(String, Option<String>)>,
        },
    }

    type AcceptedAuditStep = Option<(String, Option<(String, i64, Vec<serde_json::Value>)>)>;

    #[allow(clippy::enum_variant_names)]
    enum SchedulerEvent {
        CompileFinished {
            mod_name: String,
            mod_key: String,
            epoch: u64,
            res: Result<StagedModuleCompileOutput>,
            /// W2-RSS: the compile child's sampled peak RSS (KiB), when measured locally.
            peak_rss_kib: Option<u64>,
            inflight_lease: Option<InflightModuleLease>,
        },
        InflightPeerReady {
            mod_name: String,
            epoch: u64,
        },
        AuditBatchFinished {
            batch_mods: Vec<(String, u64)>,
            res: Result<AuditBatchWorkerResult>,
        },
        CasHashFinished {
            mod_name: String,
            mod_key: String,
            dur_ms: i64,
            res: Result<StagedCasBlobItems>,
        },
        ExternalReplayFinished {
            res: Result<BTreeMap<String, crate::kernel::CompiledModuleCsimpObservation>>,
            elapsed_ms: u128,
        },
    }

    struct CasHashJob {
        mod_name: String,
        mod_key: String,
        dur_ms: i64,
        raw_items: StagedCasBlobItems,
    }

    let mut completed_mods: HashSet<String> = fast_forwarded_clean.clone();
    let mut compiled_csimp_obs: BTreeMap<String, crate::kernel::CompiledModuleCsimpObservation> =
        initial_ext_csimp_obs.clone();
    let mut compiled_csimp_raw: HashMap<String, (Vec<String>, Vec<String>)> = HashMap::new();
    let mut probe_csimp_obs: BTreeMap<String, crate::kernel::CompiledModuleCsimpObservation> =
        initial_ext_csimp_obs;
    let mut built_shared_libs: HashSet<(PathBuf, String)> = HashSet::new();
    let mut shared_exp_memo: HashMap<(String, bool), LakeModuleExportInfo> = HashMap::new();
    let mut probe_manifest_cache: HashMap<PathBuf, Option<Result<VerifiedDepManifest, ()>>> =
        HashMap::new();
    let mut verified_manifest_cache: HashMap<PathBuf, (VerifiedDepManifest, bool)> = HashMap::new();
    let cached_ws_inputs_digest: Option<String> = workspace_lake_inputs_digest(&cfg).ok();
    let mut ready_to_evaluate: VecDeque<String> = VecDeque::new();
    for (mod_name, &deg) in &in_degree {
        if deg == 0 && !ext_blocked_mods.contains(mod_name) && !completed_mods.contains(mod_name) {
            ready_to_evaluate.push_back(mod_name.clone());
        }
    }

    ready_to_evaluate.make_contiguous().sort_by_key(|name| Reverse(priorities[name].0));
    let mut ready_compile_heap = BinaryHeap::new();
    let mut compile_keys: HashMap<String, String> = HashMap::new();
    // W1.5-WARM-C: the pre-compile wrapped `local-policy-v1` pair per module, captured at lookup
    // and carried through `PendingAuditOrigin::Compiled` so the write path can refuse publication
    // on an identity that mutated while the module was compiling.
    let mut pre_compile_local_pairs: HashMap<String, Option<(String, Option<String>)>> = HashMap::new();
    let mut module_epoch: HashMap<String, u64> = HashMap::new();
    let mut pending_audit_queue: VecDeque<String> = VecDeque::new();
    let mut pending_audit_meta: HashMap<String, PendingAuditOrigin> = HashMap::new();
    let mut audited_waiting_ancestors: HashMap<String, PerModuleAuditOutcome> = HashMap::new();
    // Tracks every module with unverified on-disk artifacts (compiled, freshly materialized,
    // or dispatched to compile) so any ancestor audit failure rolls back all speculative outputs.
    let mut unverified_published_mods: HashSet<String> = HashSet::new();
    // Modules whose speculative unlock descends from an unverified `WarmAdopted` or `CasRestored`
    // module (or a `WarmAdopted` fallback recompile before it passes audit); we avoid speculative
    // compiles beneath them so dependents never start before the ancestor passes audit.
    let mut warm_spec_tainted: HashSet<String> = HashSet::new();
    let max_lakefile_mtime = std::iter::once(&cfg.root_pkg)
        .chain(cfg.dep_pkgs.iter())
        .flat_map(|pkg| {
            [
                "lakefile.lean",
                "lakefile.toml",
                "lake-manifest.json",
                "lean-toolchain",
            ]
            .into_iter()
            .filter_map(|name| {
                fs::metadata(pkg.pkg_root.join(name))
                    .and_then(|m| m.modified())
                    .ok()
            })
        })
        .max();
    let remote_cache_url = crate::pack::resolve_remote_cache_url();
    let remote_cache_token = crate::pack::resolve_remote_cache_token();
    let mut remote_manifest_cache: Option<crate::pack::DeltaManifest> = None;

    let store_root_buf = store.root.clone();
    let cfg_ref = &cfg;
    let dag_ref = &dag;
    let build_zygote_pool_ref = build_zygote_pool.as_ref();
    let lp_ref = lean_path_env.as_str();
    let ld_ref = ld_library_path_env.as_str();
    let bwrap_ref = bwrap_bin.as_deref();
    let store_root_ref = store_root_buf.as_path();
    let rbe_endpoint_opt = if !is_untrusted && !slean_backend_active {
        crate::rbe::resolve_rbe_endpoint_from_env()
    } else {
        None
    };
    let rbe_repo_hint = if rbe_endpoint_opt.is_some() {
        crate::cache_sync::resolve_canonical_repo(None, &canon_dir, None, true)
            .unwrap_or_else(|_| "local/workspace".to_string())
    } else {
        String::new()
    };
    let rbe_endpoint_ref = rbe_endpoint_opt.as_deref();
    let rbe_repo_ref = rbe_repo_hint.as_str();
    let tainted_effects_ref = &cache_excluded_mods;
    let rbe_hits_counter = std::sync::atomic::AtomicUsize::new(0);
    let rbe_fallbacks_counter = std::sync::atomic::AtomicUsize::new(0);
    let rbe_hits_ref = &rbe_hits_counter;
    let rbe_fallbacks_ref = &rbe_fallbacks_counter;

    let wipe_node_locked = |node: &ModuleNode, preserve_lake: bool| -> Result<()> {
        if !preserve_lake {
            let lock = PUBLISH_LOCK.get_or_init(|| Mutex::new(()));
            let _guard = lock
                .lock()
                .map_err(|_| anyhow::anyhow!("Module artifact publication mutex poisoned"))?;
            let _flock_guard = acquire_publish_flock(&node.pkg_root, false)?;
            wipe_existing_module_artifacts(node)?;
        }
        Ok(())
    };

    let wipe_unverified_candidates = |meta: &HashMap<String, PendingAuditOrigin>,
                                      unverified_mods: &HashSet<String>| -> Result<()> {
        let lock = PUBLISH_LOCK.get_or_init(|| Mutex::new(()));
        let _guard = lock.lock().map_err(|_| anyhow::anyhow!("publication mutex poisoned"))?;
        {
            let mut wiped: HashSet<&str> = HashSet::new();
            for (cand_mod, origin) in meta {
                wiped.insert(cand_mod.as_str());
                let preserve_cand = match origin {
                    PendingAuditOrigin::CasRestored { preserve_lake, .. } => *preserve_lake,
                    PendingAuditOrigin::WarmAdopted { .. }
                    | PendingAuditOrigin::Compiled { .. } => {
                        preserve_project
                            || dag
                                .nodes
                                .get(cand_mod)
                                .is_some_and(|n| package_is_read_only(&canon_dir, &n.pkg_root))
                    }
                };
                if !preserve_cand {
                    if let Some(node) = dag.nodes.get(cand_mod) {
                        let _flock = acquire_publish_flock(&node.pkg_root, false)?;
                        wipe_existing_module_artifacts(node)?;
                    }
                }
            }
            for cand_mod in unverified_mods {
                if !wiped.insert(cand_mod.as_str()) {
                    continue;
                }
                let preserve_cand = preserve_project
                    || dag
                        .nodes
                        .get(cand_mod)
                        .is_some_and(|n| package_is_read_only(&canon_dir, &n.pkg_root));
                if !preserve_cand {
                    if let Some(node) = dag.nodes.get(cand_mod) {
                        let _flock = acquire_publish_flock(&node.pkg_root, false)?;
                        wipe_existing_module_artifacts(node)?;
                    }
                }
            }
        }
        Ok(())
    };

    let compile_pool_size = max_jobs.min(dag.nodes.len()).max(1);
    // W2-RSS: resource-aware compile admission (kill switch `TURBO_LEAN_RSS_SCHED=0` for A/B).
    // Effective budget = min(`TURBO_LEAN_MEM_BUDGET_MB`, `TURBO_LEAN_MAX_MEMORY_MB`,
    // `--max-memory-mb`), capped by the cgroup/meminfo budget (D1); none known -> unbounded.
    let rss_sched = crate::shm_cache::rss_sched_enabled();
    let rss_anon_budget_mb = if rss_sched {
        // P1#1: intersect BOTH explicit env budgets (`TURBO_LEAN_MEM_BUDGET_MB`,
        // `TURBO_LEAN_MAX_MEMORY_MB`) with each other and with the cgroup/meminfo-derived cap
        // (never an `or_else` override — the tightest budget wins), then scale to the R-16
        // anon share. None known -> unbounded hosts stay unbounded (D1).
        w2_rss_intersect_budgets(w2_rss_explicit_budget_mb(), crate::shm_cache::cgroup_capped_budget_mb()).map(w2_rss_anon_budget_mb)
    } else { None };
    let mut rss_admission = RssAdmissionState::new(if rss_anon_budget_mb.is_some() { w2_rss_live_memory_mb().unwrap_or(0) } else { 0 });
    let _anon_ledger_guard = crate::shm_cache::CompileAnonLedgerGuard(rss_sched);
    if rss_sched { let _ = crate::shm_cache::sync_compile_anon_ledger_mb(0); }
    let compile_work_queue: std::sync::Mutex<VecDeque<(String, String, u64, usize, bool, u64, bool)>> =
        std::sync::Mutex::new(VecDeque::new());
    let compile_work_cv = std::sync::Condvar::new();
    let compile_shutdown = std::sync::atomic::AtomicBool::new(false);
    let compile_cancel = std::sync::atomic::AtomicBool::new(false);
    let compile_work_queue_ref = &compile_work_queue;
    let compile_work_cv_ref = &compile_work_cv;
    let compile_shutdown_ref = &compile_shutdown;
    let compile_cancel_ref = &compile_cancel;

    let explicit_audit_batch_cfg = std::env::var("TURBO_LEAN_AUDIT_BATCH_SIZE")
        .ok()
        .and_then(|s| s.trim().parse::<usize>().ok())
        .filter(|&v| v > 0);
    // Keep a single active audit batch at a time; inside trusted mode, `audit.chunks`
    // parallelizes within `replay_worker_budget_with_jobs` so total concurrent audit
    // workers stay strictly memory-bounded without duplicate ClosureSnapshots.
    let audit_pool_size = 1;
    enum AuditWorkerJob {
        PrewarmZygote,
        Batch(Vec<(String, u64)>),
    }
    let audit_work_queue: std::sync::Mutex<VecDeque<AuditWorkerJob>> =
        std::sync::Mutex::new(VecDeque::new());
    let audit_work_cv = std::sync::Condvar::new();
    let audit_shutdown = std::sync::atomic::AtomicBool::new(false);
    let audit_work_queue_ref = &audit_work_queue;
    let audit_work_cv_ref = &audit_work_cv;
    let audit_shutdown_ref = &audit_shutdown;

    let t_sched = std::time::Instant::now();
    let hb_compiled = std::sync::Arc::new(std::sync::atomic::AtomicUsize::new(0));
    let hb_cached = std::sync::Arc::new(std::sync::atomic::AtomicUsize::new(0));
    let _heartbeat_guard = NativeBuildHeartbeatGuard::spawn_stderr(
        std::time::Duration::from_secs(30),
        NativeBuildHeartbeatCounters {
            compiled: std::sync::Arc::clone(&hb_compiled),
            cached: std::sync::Arc::clone(&hb_cached),
            total: dag.nodes.len(),
            tainted: cache_excluded_mods.len(),
        },
    );
    // `W2-FSYNC-BATCH`: bind this build's batch onto every scoped worker thread so their
    // publish/CAS funnels defer into the same build-local flush instead of barrier immediately.
    let build_batch_ref = &crate::db::current_dir_sync_batch();
    let mut deferred_cas_hits: Vec<String> = Vec::new();
    let scheduler_res: Result<()> = std::thread::scope(|s| {
        let (event_tx, event_rx) = std::sync::mpsc::channel::<SchedulerEvent>();

        for _ in 0..compile_pool_size {
            let tx = event_tx.clone();
            let canon_dir_ref = canon_dir.as_path();
            s.spawn(move || loop {
                // Bind the build's batch for each job so publish/CAS dir barriers defer into
                // the build-local flush; the guard pops on break/continue.
                let _batch_scope = build_batch_ref.clone().map(crate::db::DirSyncBatchScope::bind);
                let job_opt = {
                    let mut guard = compile_work_queue_ref
                        .lock()
                        .unwrap_or_else(|e| e.into_inner());
                    while guard.is_empty() && !compile_shutdown_ref.load(Ordering::SeqCst) {
                        guard = compile_work_cv_ref
                            .wait(guard)
                            .unwrap_or_else(|e| e.into_inner());
                    }
                    if compile_shutdown_ref.load(Ordering::SeqCst) && guard.is_empty() {
                        None
                    } else {
                        guard.pop_front()
                    }
                };
                let Some((mod_name, mod_key, epoch, active_workers, is_critical_path, prio_weight_ms, allow_done_shortcut)) =
                    job_opt
                else {
                    break;
                };
                if compile_cancel_ref.load(Ordering::SeqCst) {
                    let _ = tx.send(SchedulerEvent::CompileFinished {
                        mod_name,
                        mod_key,
                        epoch,
                        res: Err(anyhow::anyhow!("Compilation cancelled after ancestor audit or build failure")),
                        peak_rss_kib: None,
                        inflight_lease: None,
                    });
                    continue;
                }
                let node = dag_ref.nodes.get(&mod_name).expect("node in dag");
                let preserve_lake =
                    preserve_project || package_is_read_only(canon_dir_ref, &node.pkg_root);
                // V4-CROSS-WORKTREE-SINGLEFLIGHT: deduplicate identical in-flight module
                // compilations across concurrent worktrees sharing `TURBO_LEAN_HOME`.
                let inflight_lease = if !is_untrusted
                    && !preserve_lake
                    && !matches!(
                        cache_eligibility_ref.get(&mod_name),
                        Some(CacheEligibility::Never(_) | CacheEligibility::LocalOnly(_))
                    )
                    && !node_cache_excluded_for_mode(cfg_ref, node, kernel_audit)
                {
                    match try_acquire_or_wait_inflight_module(
                        store_root_ref,
                        trust_domain,
                        &mod_key,
                        compile_cancel_ref,
                        allow_done_shortcut,
                    ) {
                        InflightAcquireOutcome::Leader(lease) => Some(lease),
                        InflightAcquireOutcome::FollowerWoke => {
                            let _ = tx.send(SchedulerEvent::InflightPeerReady { mod_name, epoch });
                            continue;
                        }
                        InflightAcquireOutcome::Cancelled => {
                            let _ = tx.send(SchedulerEvent::CompileFinished {
                                mod_name,
                                mod_key,
                                epoch,
                                res: Err(anyhow::anyhow!("Compilation cancelled after ancestor audit or build failure")),
                                peak_rss_kib: None,
                                inflight_lease: None,
                            });
                            continue;
                        }
                        InflightAcquireOutcome::Bypass => None,
                    }
                } else {
                    None
                };
                // W2-RSS P1#2: a panicking compile worker still yields exactly ONE failed
                // completion (no peak sample) below, so `in_flight_compiles` and the module's
                // RSS reservation are always released and the scheduler cannot deadlock.
                // W1.5-WARM-A census: compile spawn→exit (RBE attempt and local fallback incl.).
                let census_compile_t = Instant::now();
                let (res, peak_rss_kib) = w2_rss_catch_job_panic(|| {
                let mut rbe_res: Option<Result<StagedModuleCompileOutput>> = None;
                let mut used_rbe_fallback = false;
                if let Some(rbe_ep) = rbe_endpoint_ref {
                    if !is_untrusted && !preserve_lake && !tainted_effects_ref.contains(&mod_name) {
                        match crate::rbe::try_compile_module_via_rbe(
                            rbe_ep,
                            store_root_ref,
                            cfg_ref,
                            dag_ref,
                            node,
                            &mod_key,
                            prio_weight_ms,
                            rbe_repo_ref,
                        ) {
                            Ok(Some((dur_ms, diag, tmp_dir))) => {
                                let tmp_guard = TempDirGuard(tmp_dir);
                                if let Ok(setup_json) =
                                    build_setup_json(cfg_ref, dag_ref, node, None, None)
                                {
                                    if let Ok(setup_bytes) = serde_json::to_vec(&setup_json) {
                                        let _ = write_ephemeral_sidecar_atomic(
                                            &module_setup_json_path(node),
                                            &setup_bytes,
                                        );
                                    }
                                }
                                rbe_hits_ref.fetch_add(1, Ordering::Relaxed);
                                rbe_res = Some(Ok((dur_ms, diag, tmp_guard)));
                            }
                            Ok(None) => {
                                rbe_fallbacks_ref.fetch_add(1, Ordering::Relaxed);
                                used_rbe_fallback = true;
                            }
                            Err(e)
                                if e.downcast_ref::<crate::rbe::RbeBlobTamperError>()
                                    .is_some() =>
                            {
                                rbe_res = Some(Err(e));
                            }
                            Err(_) => {
                                rbe_fallbacks_ref.fetch_add(1, Ordering::Relaxed);
                                used_rbe_fallback = true;
                            }
                        }
                    }
                }
                let (res, peak_rss_kib) = match rbe_res {
                    Some(done) => (done, None),
                    None => {
                        // `R-14`: force `LEAN_NUM_THREADS=1` (`usize::MAX / 2` active workers)
                        // whenever `--remote` / `TURBO_LEAN_RBE_URL` falls back locally.
                        let eff_workers = if used_rbe_fallback || rbe_endpoint_ref.is_some() {
                            usize::MAX / 2
                        } else {
                            active_workers
                        };
                        let compiled = compile_single_module_staged_with_priority(
                            cfg_ref,
                            dag_ref,
                            node,
                            &node.pkg_root,
                            lp_ref,
                            ld_ref,
                            is_untrusted,
                            bwrap_ref,
                            preserve_lake,
                            eff_workers,
                            is_critical_path,
                            // W2-WARM-LOCAL-REUSE (Astra v1): the extended ambient env scrubber
                            // applies strictly to `CacheEligibility::LocalOnly` compiles — the
                            // only class whose `local-policy-v1` identity hashes
                            // `local_policy_child_env` and the only class proven
                            // `mask_is_policy_only` (zero host-read/elab-effect bits).
                            local_reuse_mask(cache_eligibility_ref, &mod_name).is_some(),
                            build_zygote_pool_ref,
                        );
                        // W2-RSS: take this thread's sampled per-child peak RSS for the
                        // online estimator and the advisory per-module peak-RSS receipt.
                        (compiled, crate::shm_cache::take_last_child_peak_rss_kib())
                    }
                };
                census_us(&mod_name, "compile_us", census_compile_t);
                (res, peak_rss_kib)
                }).unwrap_or_else(|_| (Err(anyhow::anyhow!("compile worker panicked")), None));
                let _ = tx.send(SchedulerEvent::CompileFinished {
                    mod_name,
                    mod_key,
                    epoch,
                    res,
                    peak_rss_kib,
                    inflight_lease,
                });
            });
        }

        let result_tx = event_tx.clone();
        let audit_worker_count = if kernel_audit { audit_pool_size } else { 0 };
        for _ in 0..audit_worker_count {
            let tx = event_tx.clone();
            s.spawn(move || {
                let _batch_scope = build_batch_ref.clone().map(crate::db::DirSyncBatchScope::bind);
                let mut zygote_ready: Option<Result<()>> = if zygote_prewarmed {
                    Some(Ok(()))
                } else {
                    None
                };
                let ensure_zygote = |state: &mut Option<Result<()>>| -> Result<()> {
                    if state.is_none() {
                        *state = Some(
                            crate::zygote::ensure_zygote_binary_at(
                                store_root_ref,
                                &cfg_ref.lean_bin,
                                &crate::zygote::build_auditor_bootstrap_env(cfg_ref),
                            )
                            .map(|_| ()),
                        );
                    }
                    match state {
                        Some(Ok(())) => Ok(()),
                        Some(Err(e)) => Err(anyhow::anyhow!("{e:#}")),
                        None => unreachable!(),
                    }
                };
                let mut epoch_closure = crate::zygote::EpochAuditClosure::default();
                loop {
                    let job_opt = {
                        let mut guard = audit_work_queue_ref
                            .lock()
                            .unwrap_or_else(|e| e.into_inner());
                        while guard.is_empty() && !audit_shutdown_ref.load(Ordering::SeqCst) {
                            guard = audit_work_cv_ref
                                .wait(guard)
                                .unwrap_or_else(|e| e.into_inner());
                        }
                        if audit_shutdown_ref.load(Ordering::SeqCst) && guard.is_empty() {
                            None
                        } else {
                            guard.pop_front()
                        }
                    };
                    let Some(job) = job_opt else {
                        break;
                    };
                    match job {
                        AuditWorkerJob::PrewarmZygote => {
                            let _ = ensure_zygote(&mut zygote_ready);
                        }
                        AuditWorkerJob::Batch(batch_mods) => {
                            let batch_names: Vec<String> =
                                batch_mods.iter().map(|(m, _)| m.clone()).collect();
                            let res = ensure_zygote(&mut zygote_ready).and_then(|()| {
                                run_audit_or_replay_batch_worker_with_epoch(
                                    store_root_ref,
                                    cfg_ref,
                                    dag_ref,
                                    &batch_names,
                                    lp_ref,
                                    is_untrusted,
                                    &mut epoch_closure,
                                )
                            });
                            let _ = tx.send(SchedulerEvent::AuditBatchFinished { batch_mods, res });
                        }
                    }
                }
            });
        }

        let mut in_flight_ext_replay = false;
        if let Some((audit_vec, replay_vec, dump_vec)) = deferred_ext_replay.take() {
            in_flight_ext_replay = true;
            let tx = event_tx.clone();
            s.spawn(move || {
                let _batch_scope = build_batch_ref.clone().map(crate::db::DirSyncBatchScope::bind);
                let t_bg = std::time::Instant::now();
                let res = TurboStore::open(Some(store_root_ref))
                    .context("Failed to open TurboStore for overlapped external `.olean` replay")
                    .and_then(|mut bg_store| {
                        if !audit_vec.is_empty() {
                            crate::zygote::replay_and_audit_modules_with_zygote_snapshot(
                                &mut bg_store,
                                cfg_ref,
                                &audit_vec,
                                &replay_vec,
                                lp_ref,
                                None,
                            )
                            .map(|_| ())
                            .context("External dependency `.olean` failed independent kernel replay/audit")?;
                        } else {
                            crate::zygote::kernel_replay_modules_with_zygote(
                                &mut bg_store,
                                cfg_ref,
                                &replay_vec,
                                lp_ref,
                            )
                            .context("External dependency `.olean` failed independent kernel replay")?;
                        }
                        if dump_vec.is_empty() || !cfg_ref.lean_bin.is_file() {
                            return Ok(BTreeMap::new());
                        }
                        let snap = crate::zygote::materialize_bound_audit_closure(
                            cfg_ref, &dump_vec, lp_ref,
                        )?;
                        let (snap_lp, _) = crate::zygote::ensure_bound_audit_closure(
                            &snap,
                            "ext_csimp_dump_before",
                        )?;
                        let pinned_fd = crate::zygote::snapshot_pinned_dir_raw_fd(&snap);
                        let reply = crate::zygote::dump_module_csimp_with_zygote(
                            &bg_store.root,
                            cfg_ref,
                            &dump_vec,
                            &snap_lp,
                            &[],
                            false,
                            pinned_fd,
                        )?;
                        let _ = crate::zygote::ensure_bound_audit_closure(
                            &snap,
                            "ext_csimp_dump_after",
                        )?;
                        let parsed = crate::zygote::parse_dump_module_csimp_reply(&reply)?;
                        let mut out = BTreeMap::new();
                        for (m, (obs, raw)) in parsed {
                            if let Some(dig) =
                                crate::zygote::snapshot_module_artifact_set_digest(&snap, &m)
                            {
                                let _ = crate::zygote::store_compiled_module_csimp_observation(
                                    &mut bg_store,
                                    &cfg_ref.toolchain,
                                    &dig,
                                    &obs.imports,
                                    &raw,
                                    trust_domain,
                                );
                            }
                            out.insert(m, obs);
                        }
                        Ok(out)
                    });
                let elapsed_ms = t_bg.elapsed().as_millis();
                eprintln!(
                    "[turbo-lean] ext_replay_done (overlapped): elapsed_s={:.1}",
                    t_bg.elapsed().as_secs_f64()
                );
                let _ = tx.send(SchedulerEvent::ExternalReplayFinished { res, elapsed_ms });
            });
        }

        let (cas_tx, cas_rx) = std::sync::mpsc::channel::<CasHashJob>();
        {
            let tx = event_tx.clone();
            s.spawn(move || {
                let _batch_scope = build_batch_ref.clone().map(crate::db::DirSyncBatchScope::bind);
                while let Ok(mut job) = cas_rx.recv() {
                    record_scheduler_test_event(
                        "cas_hash_start",
                        std::slice::from_ref(&job.mod_name),
                    );
                    for item in &mut job.raw_items {
                        if item.0.is_empty() {
                            item.0 = blake3::hash(&item.1).to_hex().to_string();
                        }
                    }
                    record_scheduler_test_event(
                        "cas_hash_end",
                        std::slice::from_ref(&job.mod_name),
                    );
                    let _ = tx.send(SchedulerEvent::CasHashFinished {
                        mod_name: job.mod_name,
                        mod_key: job.mod_key,
                        dur_ms: job.dur_ms,
                        res: Ok(job.raw_items),
                    });
                }
            });
        }

        drop(event_tx);

        let mut in_flight_compiles: usize = 0;
        let mut in_flight_audits: usize = 0;
        let mut in_flight_cas: usize = 0;
        // W2-C05-BATCH-CAS: buffer `CasHashFinished` commits and publish them in grouped batches
        // (one epoch seal pair + one SQLite commit per flush instead of one per module).
        // `TURBO_LEAN_BATCH_CAS_COMMIT=0` restores the per-module path verbatim (A/B kill-switch).
        let batch_cas_commit_enabled =
            std::env::var("TURBO_LEAN_BATCH_CAS_COMMIT").ok().is_none_or(|v| v.trim() != "0");
        let mut pending_cas_commits: Vec<PendingCasCommit> = Vec::new();
        let mut pending_cas_bytes: usize = 0;
        let mut active_inflight_leases: HashMap<String, InflightModuleLease> = HashMap::new();
        let mut inflight_woken: HashSet<(String, u64)> = HashSet::new();
        let push_remote_enabled = kernel_audit && !is_untrusted && trust_domain == "trusted";
        let flush_pending = |store: &mut TurboStore, pending: Vec<PendingCasCommit>, remote_manifest_cache: &mut Option<crate::pack::DeltaManifest>| {
            if pending.is_empty() { return Ok(()); }
            flush_pending_cas_commits(store, pending, &cfg.toolchain, trust_domain, pin_level, &dag, remote_cache_url.as_deref().map(|u| (u, remote_cache_token.as_deref())), remote_manifest_cache, push_remote_enabled, is_untrusted)
        };
        let mut sent_zygote_prewarm: bool = zygote_prewarmed || !kernel_audit;
        let mut fatal_err: Option<anyhow::Error> = None;
        let mut mutated_mods: HashSet<String> = HashSet::new();
        let mut prof_cas_lookup_us: u128 = 0;
        let mut prof_cas_verify_us: u128 = 0;
        let mut prof_cas_finalize_us: u128 = 0;
        let mut prof_sidecar_skip: usize = 0;
        let mut prof_sidecar_emit: usize = 0;
        let mut pending_csimp_obs: HashMap<
            String,
            (crate::kernel::CompiledModuleCsimpObservation, Vec<String>),
        > = HashMap::new();

        let compute_dep_csimp_posture = |node: &ModuleNode,
                                         active_obs: &BTreeMap<
            String,
            crate::kernel::CompiledModuleCsimpObservation,
        >|
         -> (Option<String>, bool) {
            compute_dep_csimp_posture_for_node(&dag, node, active_obs)
        };

        loop {
            if fatal_err.is_none() {
                // V4-PARALLEL-CAS-VERIFY + V5-BATCH-SQL-CAS: batch SQLite CAS lookups
                // (`WHERE a.action_key IN (...)`) and read-only CAS on-disk verification across
                // worker threads under one `PUBLISH_LOCK` + one shared flock per package.
                if !preserve_project && !is_untrusted && !slean_backend_active && !census_enabled() {
                    let mut serial_fallback: VecDeque<String> = VecDeque::new();
                    let mut par_trace_memo: HashMap<(String, u64), Vec<serde_json::Value>> = HashMap::new();
                    let mut par_csimp_memo: HashMap<(String, u64), crate::kernel::CompiledModuleCsimpObservation> = HashMap::new();
                    while ready_to_evaluate.len() >= 2 {
                        struct WaveCand { mod_name: String, mod_key: String, fallback_c_key_opt: Option<String>, dep_csimp_posture_digest: Option<String> }
                        struct ParCasItem {
                            mod_name: String, mod_key: String, hit_key: String, needs_touch: bool,
                            dep_csimp_posture_digest: Option<String>,
                            checked_outputs: Vec<BlobEntry>, trace_log: Vec<serde_json::Value>,
                            csimp_obs: Option<crate::kernel::CompiledModuleCsimpObservation>,
                        }
                        let (mut wave_cands, mut wave_fallback) = (Vec::<WaveCand>::new(), Vec::new());
                        while let Some(mod_name) = ready_to_evaluate.pop_front() {
                            if ext_blocked_mods.contains(&mod_name) || evaluated_mods.contains(&mod_name) { continue; }
                            let verified_ready = in_degree.get(&mod_name).copied().unwrap_or(0) == 0;
                            if !verified_ready && (spec_in_degree.get(&mod_name).copied().unwrap_or(0) != 0
                                || dag.nodes.get(&mod_name).is_some_and(|n| !n.direct_dag_deps.iter().all(|imp| probe_tier_digests.contains_key(imp))))
                            { continue; }
                            let node = dag.nodes.get(&mod_name).expect("ready module in dag");
                            if package_is_read_only(&canon_dir, &node.pkg_root) || cache_excluded_mods.contains(&mod_name) || node_cache_excluded_for_mode(&cfg, node, kernel_audit) {
                                wave_fallback.push(mod_name); continue;
                            }
                            let active_tiers = if verified_ready { &tier_digests } else { &probe_tier_digests };
                            let Ok((dep_digests_vec, _, dynlib_digests)) = gather_module_dep_digests_and_dynlibs(&cfg, &dag, node, active_tiers) else {
                                wave_fallback.push(mod_name); continue;
                            };
                            let active_obs = if verified_ready { &compiled_csimp_obs } else { &probe_csimp_obs };
                            let (dep_csimp_posture_digest, _) = compute_dep_csimp_posture(node, active_obs);
                            let Ok((mod_key, fallback_c_key_opt)) = compute_module_cas_key_pair_with_dynlibs_and_csimp(
                                &cfg, node, &dep_digests_vec, node.needs_c, !node.needs_c, &dynlib_digests, dep_csimp_posture_digest.as_deref(),
                            ) else { wave_fallback.push(mod_name); continue; };
                            wave_cands.push(WaveCand { mod_name, mod_key, fallback_c_key_opt, dep_csimp_posture_digest });
                        }
                        if wave_cands.len() < 2 {
                            serial_fallback.extend(wave_cands.into_iter().map(|c| c.mod_name));
                            serial_fallback.extend(wave_fallback);
                            break;
                        }
                        let t_cas_lookup = profile_phases.then(Instant::now);
                        let primary_refs: Vec<&str> = wave_cands.iter().map(|c| c.mod_key.as_str()).collect();
                        let batch_res = store.get_cached_actions_batch_raw(&primary_refs, trust_domain).and_then(|mut m| {
                            let fb_refs: Vec<&str> = wave_cands.iter().filter(|c| !m.contains_key(&c.mod_key))
                                .filter_map(|c| c.fallback_c_key_opt.as_deref()).collect();
                            if !fb_refs.is_empty() { m.extend(store.get_cached_actions_batch_raw(&fb_refs, trust_domain)?); }
                            Ok(m)
                        });
                        if let Some(t) = t_cas_lookup { prof_cas_lookup_us += t.elapsed().as_micros(); }
                        let batch_hits = match batch_res {
                            Ok(m) => m,
                            Err(e) => { fatal_err = Some(e); break; }
                        };
                        let mut wave_items = Vec::<ParCasItem>::with_capacity(wave_cands.len());
                        for cand in wave_cands {
                            let node = dag.nodes.get(&cand.mod_name).expect("ready module in dag");
                            let hit_pair = batch_hits.get(&cand.mod_key).cloned().map(|(o, nt)| (cand.mod_key.clone(), o, nt)).or_else(|| {
                                cand.fallback_c_key_opt.as_ref().and_then(|ck| batch_hits.get(ck).cloned().map(|(o, nt)| (ck.clone(), o, nt)))
                            });
                            let target_root = if node.pkg_root.starts_with(&canon_dir) { &canon_dir } else { &node.pkg_root };
                            let Some((hit_key, outputs, needs_touch)) = hit_pair.filter(|(_, o, _)| cas_outputs_bound_to_node(o, target_root, node)) else {
                                wave_fallback.push(cand.mod_name); continue;
                            };
                            let mut cas_trace_log: Option<Vec<serde_json::Value>> = Some(Vec::new());
                            for entry in outputs.iter().filter(|e| e.rel_path == "thm:trace_log") {
                                let mkey = (entry.blob_hash.clone(), entry.size_bytes);
                                cas_trace_log = par_trace_memo.get(&mkey).cloned().or_else(|| {
                                    let parsed = store.read_blob_verified(&entry.blob_hash).ok().filter(|b| b.len() as u64 == entry.size_bytes && blake3::hash(b).to_hex().as_str() == entry.blob_hash).and_then(|b| serde_json::from_slice::<Vec<serde_json::Value>>(&b).ok())?;
                                    par_trace_memo.insert(mkey, parsed.clone()); Some(parsed)
                                });
                                if cas_trace_log.is_none() { break; }
                            }
                            let mut csimp_it = outputs.iter().filter(|e| e.rel_path == "thm:csimp_posture");
                            let cas_csimp_obs = match (csimp_it.next(), csimp_it.next()) {
                                (None, _) => Some(None),
                                (Some(e), None) => par_csimp_memo.get(&(e.blob_hash.clone(), e.size_bytes)).cloned().map(Some).or_else(|| {
                                    let obs_opt = crate::zygote::read_cached_csimp_posture_blob(store, &outputs).ok()?;
                                    if let Some(ref obs) = obs_opt { par_csimp_memo.insert((e.blob_hash.clone(), e.size_bytes), obs.clone()); }
                                    Some(obs_opt)
                                }),
                                _ => crate::zygote::read_cached_csimp_posture_blob(store, &outputs).ok(),
                            };
                            let (Some(trace_log), Some(csimp_obs)) = (cas_trace_log, cas_csimp_obs) else { wave_fallback.push(cand.mod_name); continue; };
                            let checked_outputs: Vec<BlobEntry> = outputs.into_iter().filter(|e| !e.rel_path.starts_with("thm:") && (node.needs_c || e.kind != "c")).collect();
                            evaluated_mods.insert(cand.mod_name.clone());
                            wave_items.push(ParCasItem { mod_name: cand.mod_name, mod_key: cand.mod_key, hit_key, needs_touch, dep_csimp_posture_digest: cand.dep_csimp_posture_digest, checked_outputs, trace_log, csimp_obs });
                        }
                        if wave_items.len() < 2 {
                            for item in wave_items { evaluated_mods.remove(&item.mod_name); serial_fallback.push_back(item.mod_name); }
                            serial_fallback.extend(wave_fallback); break;
                        }
                        let (t_cas_verify, allow_shm_hash) = (profile_phases.then(Instant::now), !crate::shm_cache::is_untrusted_shm_bypass_active());
                        let batch_refs: Vec<(&ModuleNode, &Path, &[BlobEntry])> = wave_items.iter().map(|item| {
                            let node = dag.nodes.get(&item.mod_name).expect("node in dag");
                            (node, if node.pkg_root.starts_with(&canon_dir) { canon_dir.as_path() } else { node.pkg_root.as_path() }, item.checked_outputs.as_slice())
                        }).collect();
                        let batch_res = verify_cas_batch_parallel(&batch_refs, max_lakefile_mtime, allow_shm_hash);
                        if let Some(t) = t_cas_verify { prof_cas_verify_us += t.elapsed().as_micros(); }
                        let (mut parallel_hits, mut consumed_hits) = (0usize, Vec::<(String, bool)>::new());
                        match batch_res {
                            Ok(results) => for (item, res) in wave_items.into_iter().zip(results) {
                                if let Ok(Some(cas_tiers)) = res {
                                    parallel_hits += 1;
                                    consumed_hits.push((item.hit_key, item.needs_touch));
                                    let dig = cas_tiers.full.clone();
                                    if let Some(ref obs) = item.csimp_obs { probe_csimp_obs.insert(item.mod_name.clone(), obs.clone()); }
                                    if !shared_lib_local_mods.contains(&item.mod_name) {
                                        probe_olean_digests.insert(item.mod_name.clone(), dig.clone());
                                        probe_tier_digests.insert(item.mod_name.clone(), cas_tiers);
                                        spec_unlocked.insert(item.mod_name.clone());
                                        warm_spec_tainted.insert(item.mod_name.clone());
                                        if let Some(deps) = dependents.get(&item.mod_name) {
                                            for dep_child in deps {
                                                if ext_blocked_mods.contains(dep_child) { continue; }
                                                if let Some(sdeg) = spec_in_degree.get_mut(dep_child) {
                                                    *sdeg = sdeg.saturating_sub(1);
                                                    if *sdeg == 0 && !evaluated_mods.contains(dep_child)
                                                        && dag.nodes.get(dep_child).is_some_and(|cn| compute_module_raw_import_dynlibs(&dag, cn).iter().all(|dp| dp.is_file()))
                                                    { ready_to_evaluate.push_back(dep_child.clone()); }
                                                }
                                            }
                                        }
                                    }
                                    pending_audit_meta.insert(item.mod_name.clone(), PendingAuditOrigin::CasRestored {
                                        dig, mod_key: item.mod_key, preserve_lake: false, materialized_freshly: false,
                                        allow_sidecar_shm: !slean_backend_active || kernel_audit, trace_log: item.trace_log, csimp_obs: item.csimp_obs,
                                        csimp_posture_key: item.dep_csimp_posture_digest,
                                    });
                                    pending_audit_queue.push_back(item.mod_name);
                                } else {
                                    evaluated_mods.remove(&item.mod_name);
                                    serial_fallback.push_back(item.mod_name);
                                }
                            },
                            Err(_) => for item in wave_items { evaluated_mods.remove(&item.mod_name); serial_fallback.push_back(item.mod_name); },
                        }
                        if !consumed_hits.is_empty() { store.record_cached_action_hits(consumed_hits.iter().map(|(k, nt)| (k.as_str(), *nt)), &mut deferred_cas_hits); }
                        serial_fallback.extend(wave_fallback);
                        if parallel_hits == 0 { break; }
                    }
                    if fatal_err.is_none() {
                        ready_to_evaluate.extend(serial_fallback);
                    }
                }
                while fatal_err.is_none() {
                    let Some(mod_name) = ready_to_evaluate.pop_front() else { break; };
                    if ext_blocked_mods.contains(&mod_name) {
                        continue;
                    }
                    let verified_ready = in_degree.get(&mod_name).copied().unwrap_or(0) == 0;
                    if !verified_ready {
                        if spec_in_degree.get(&mod_name).copied().unwrap_or(0) != 0 {
                            continue;
                        }
                        if let Some(node) = dag.nodes.get(&mod_name) {
                            let all_upstream_probed = node
                                .direct_dag_deps
                                .iter()
                                .all(|imp| probe_tier_digests.contains_key(imp));
                            if !all_upstream_probed {
                                continue;
                            }
                        }
                    }
                    if !evaluated_mods.insert(mod_name.clone()) {
                        continue;
                    }
                    let eval_res: Result<()> = (|| {
                        let node = dag.nodes.get(&mod_name).expect("ready module in dag");
                        let preserve_lake =
                            preserve_project || package_is_read_only(&canon_dir, &node.pkg_root);
                        let (dep_digests_vec, raw_imp_dynlibs, dynlib_digests) = {
                            let active_tiers = if verified_ready {
                                &tier_digests
                            } else {
                                &probe_tier_digests
                            };
                            gather_module_dep_digests_and_dynlibs(&cfg, &dag, node, active_tiers)?
                        };
                        // Per-dependency posture observation (review 26582022): coverage is the
                        // node's own reachable closure, never the global observation snapshot.
                        let (dep_csimp_posture_digest, dep_csimp_posture_observed) = {
                            let active_obs = if verified_ready { &compiled_csimp_obs } else { &probe_csimp_obs };
                            compute_dep_csimp_posture(node, active_obs)
                        };
                        let (mod_key, fallback_c_key_opt) =
                            compute_module_cas_key_pair_with_dynlibs_and_csimp(
                                &cfg,
                                node,
                                &dep_digests_vec,
                                node.needs_c,
                                !node.needs_c,
                                &dynlib_digests,
                                dep_csimp_posture_digest.as_deref(),
                            )?;
                        let node_has_elab_host_effects = cache_excluded_mods.contains(&mod_name)
                            || node_cache_excluded_for_mode(&cfg, node, kernel_audit);
                        // W1.5-WARM-C: an eligible `LocalOnly` module looks up, restores, and
                        // publishes the `local_unaudited` CAS strictly under its `local-policy-v1`
                        // wrapped pair. The same pair (from this one collection) drives the lookup
                        // below, the C-superset fallback, the snapshot revalidation before
                        // materialization, and the post-compile publication. An uncollectable
                        // identity forecloses reuse for this run — never a raw v8 fallback — and
                        // non-fast-local modes never take this path (audit/untrusted keep WARM-B
                        // default deny; `LocalOnly` verdicts do not even exist under kernel audit).
                        let local_pair = |posture: Option<&str>, observed: bool| {
                            local_reuse_mask(&cache_eligibility, &mod_name).and_then(|mask| {
                                try_collect_local_policy_identity(&cfg, &dag, node, trust_domain, mask, &lean_path_env, &ld_library_path_env, &dep_digests_vec, posture, observed)
                                    .map(|id| wrap_local_policy_key_pair(&id, &mod_key, fallback_c_key_opt.as_deref()))
                            })
                        };
                        let local_pair_opt = local_reuse.then(|| local_pair(dep_csimp_posture_digest.as_deref(), dep_csimp_posture_observed)).flatten();
                        if census_enabled() {
                            let (census_key, census_alt_key) = local_pair_opt.clone().unwrap_or_else(|| (mod_key.clone(), fallback_c_key_opt.clone()));
                            census_update(&mod_name, serde_json::json!({
                                "key": &census_key, "alt_c_key": &census_alt_key, "lookup_domain": trust_domain,
                                "input_component_digests": dep_digests_vec.iter().collect::<std::collections::BTreeSet<_>>(),
                            }));
                        }
                        let t_cas_lookup = profile_phases.then(Instant::now);
                        let mut cas_hit_outputs: Option<Vec<BlobEntry>> = None;
                        if !node_has_elab_host_effects {
                            if let Some(outputs) =
                                store.get_cached_action_deferred(&mod_key, trust_domain, &mut deferred_cas_hits)?
                            {
                                cas_hit_outputs = Some(outputs);
                            } else if let Some(ref c_key) = fallback_c_key_opt {
                                if let Some(outputs) =
                                    store.get_cached_action_deferred(c_key, trust_domain, &mut deferred_cas_hits)?
                                {
                                    cas_hit_outputs = Some(outputs);
                                }
                            }
                        } else if let Some((lp_key, lf_key)) = &local_pair_opt {
                            if let Some(outputs) = store.get_cached_action_deferred(lp_key, trust_domain, &mut deferred_cas_hits)? { cas_hit_outputs = Some(outputs); }
                            else if let Some(ref c_key) = lf_key { if let Some(outputs) = store.get_cached_action_deferred(c_key, trust_domain, &mut deferred_cas_hits)? { cas_hit_outputs = Some(outputs); } }
                        }
                        if let Some(t) = t_cas_lookup {
                            prof_cas_lookup_us += t.elapsed().as_micros();
                        }
                        // Post-lock `local_pair` revalidation under `PUBLISH_LOCK` below strictly
                        // dominates any pre-lock re-collection (avoiding redundant dep hashing).
                        if kernel_audit && !node_has_elab_host_effects && cas_hit_outputs.is_none() {
                            if let Some(ref rem_url) = remote_cache_url {
                                let mut wanted = vec![mod_key.clone()];
                                if let Some(ref c_key) = fallback_c_key_opt {
                                    wanted.push(c_key.clone());
                                }
                                if crate::pack::try_pull_remote_module_action(
                                    store,
                                    rem_url,
                                    remote_cache_token.as_deref(),
                                    &mut remote_manifest_cache,
                                    &wanted,
                                    trust_domain,
                                    is_untrusted,
                                )
                                .unwrap_or(false)
                                {
                                    replay_batch.refresh_replay_hmac_key(store);
                                    if let Some(outputs) =
                                        store.get_cached_action_deferred(&mod_key, trust_domain, &mut deferred_cas_hits)?
                                    {
                                        cas_hit_outputs = Some(outputs);
                                    } else if let Some(ref c_key) = fallback_c_key_opt {
                                        if let Some(outputs) =
                                            store.get_cached_action_deferred(c_key, trust_domain, &mut deferred_cas_hits)?
                                        {
                                            cas_hit_outputs = Some(outputs);
                                        }
                                    }
                                }
                            }
                        }
                        let target_root = if node.pkg_root.starts_with(&canon_dir) {
                            &canon_dir
                        } else {
                            &node.pkg_root
                        };
                        let had_cas_hit = cas_hit_outputs.is_some();
                        // Census: a hit whose stored outputs do not bind to this node fell back to
                        // compile — an artifact mismatch, not a plain miss.
                        let cas_hit_outputs = cas_hit_outputs
                            .filter(|o| cas_outputs_bound_to_node(o, target_root, node))
                            // W1.5-WARM-C: a `LocalOnly` restore validates the complete output set
                            // before it may materialize — only the expected `thm:*` sidecars,
                            // every row's `kind` bound to its path role, and a `thm:local_manifest`
                            // binding (module, action key, kind, path, size, content hash) over
                            // the complete set. Any forgery refuses the whole hit to the compile
                            // path.
                            .filter(|o| local_pair_opt.as_ref().is_none_or(|(lp_key, _)| validate_local_only_output_set(o, &mod_name, lp_key, node.needs_c, store).is_some()));
                        if had_cas_hit && cas_hit_outputs.is_none() { census_cause(&mod_name, "artifact_mismatch"); }
                        let census_restore_t = Instant::now();
                        if let Some(outputs) = cas_hit_outputs {
                            let t_cas_verify = profile_phases.then(Instant::now);
                            let allow_sidecar_shm = local_pair_opt.is_none()
                                && !is_untrusted
                                && (!slean_backend_active || kernel_audit);
                            let cas_restored_dig_opt = {
                                let lock = PUBLISH_LOCK.get_or_init(|| Mutex::new(()));
                                let _guard = lock.lock().map_err(|_| {
                                    anyhow::anyhow!("Module artifact publication mutex poisoned")
                                })?;
                                // Acquire a shared flock first so no-op CAS hits that already match
                                // on disk never take an exclusive flock or wipe in-process memos.
                                // Only upgrade to an exclusive flock when materialization is needed.
                                let mut _flock_guard = acquire_publish_flock_mode(
                                    &node.pkg_root,
                                    false,
                                    preserve_lake,
                                )?;
                                let mut cas_trace_log: Option<Vec<serde_json::Value>> =
                                    Some(Vec::new());
                                for entry in
                                    outputs.iter().filter(|e| e.rel_path == "thm:trace_log")
                                {
                                    let parsed = store
                                        .read_blob_verified(&entry.blob_hash)
                                        .ok()
                                        .filter(|b| {
                                            b.len() as u64 == entry.size_bytes
                                                && blake3::hash(b).to_hex().as_str()
                                                    == entry.blob_hash
                                        })
                                        .and_then(|b| {
                                            serde_json::from_slice::<Vec<serde_json::Value>>(&b)
                                                .ok()
                                        });
                                    match parsed {
                                        Some(log_entries) => cas_trace_log = Some(log_entries),
                                        None => {
                                            cas_trace_log = None;
                                            break;
                                        }
                                    }
                                }
                                // G1 fail-closed: validate `thm:csimp_posture` metadata blob if
                                // present; any tampered, corrupt, or unparseable blob refuses the
                                // CAS hit and forces a full rebuild + re-audit.
                                let cas_csimp_obs: Option<
                                    Option<crate::kernel::CompiledModuleCsimpObservation>,
                                > = match crate::zygote::read_cached_csimp_posture_blob(
                                    store, &outputs,
                                ) {
                                    Ok(obs_opt) => Some(obs_opt),
                                    Err(_) => None,
                                };
                                // W1.5-WARM-C post-lock revalidation: the identity inputs (source
                                // bytes, dep artifact sets, plugins, child env, policy) may have
                                // drifted between the pre-lookup collection and this PUBLISH_LOCK/
                                // flock acquisition; any drift discards the staged hit to the
                                // compile path (wipe + fallback below), never a stale restore.
                                if cas_trace_log.is_some() && local_pair_opt.is_some() {
                                    let _bypass_memo = LocalPolicyHashMemoBypassGuard::enter();
                                    if local_pair(dep_csimp_posture_digest.as_deref(), dep_csimp_posture_observed).as_ref() != local_pair_opt.as_ref() {
                                        cas_trace_log = None; census_cause(&mod_name, "posture_mismatch");
                                    }
                                }
                                let checked_outputs: Vec<BlobEntry> = outputs
                                    .iter()
                                    .filter(|e| {
                                        !e.rel_path.starts_with("thm:")
                                            && (node.needs_c || e.kind != "c")
                                    })
                                    .cloned()
                                    .collect();
                                // W1.5-WARM-C: a `LocalOnly` restore never trusts stat/shm
                                // memoization — every verified entry's bytes on disk are truly
                                // rehashed below (`allow_shm_hash = false`).
                                let allow_shm_hash = local_pair_opt.is_none() && !is_untrusted && !crate::shm_cache::is_untrusted_shm_bypass_active();
                                let expected_set: HashSet<PathBuf> = checked_outputs
                                    .iter()
                                    .map(|e| target_root.join(&e.rel_path))
                                    .collect();
                                let mut paths: Vec<_> = olean_artifact_paths(&node.olean_path)
                                    .into_iter()
                                    .map(|(_, p)| p)
                                    .collect();
                                paths.extend(
                                    checked_outputs
                                        .iter()
                                        .map(|e| target_root.join(&e.rel_path)),
                                );
                                let tiers_from_verified = |flock: &crate::shm_cache::PublishFlockGuard, verified: &HashMap<PathBuf, [u8; 32]>| -> Result<ModuleArtifactTierDigests> {
                                    let art_paths = olean_artifact_paths(&node.olean_path);
                                    let direct: Option<Vec<Option<[u8; 32]>>> = art_paths.iter().map(|(_, ap)| {
                                        verified.get(ap).copied().map(Some).or_else(|| fs::symlink_metadata(ap).is_err().then_some(None))
                                    }).collect();
                                    if let Some(dh) = direct.filter(|h| h[0].is_some()) {
                                        Ok(ModuleArtifactTierDigests {
                                            full: compose_tagged_artifact_digest(b"olean-art-v2\n", &art_paths, &dh, &[0, 1, 2, 3, 4, 5]),
                                            dep_export: compose_tagged_artifact_digest(b"olean-export-v2\n", &art_paths, &dh, &[0, 4, 5]),
                                            dep_meta: compose_tagged_artifact_digest(b"olean-meta-v1\n", &art_paths, &dh, &[0, 4, 5]),
                                        })
                                    } else {
                                        compute_module_artifact_tier_digests_locked(&node.olean_path, Some(flock))
                                    }
                                };
                                let verify_outputs_into = |verified: &mut HashMap<PathBuf, [u8; 32]>| -> bool {
                                    validate_materialized_module_artifacts(node, preserve_lake) && checked_outputs.iter().all(|entry| {
                                        let p = target_root.join(&entry.rel_path);
                                        hash_single_artifact_file_cached(&p, false, allow_shm_hash).is_ok_and(|h| {
                                            let ok = h.stat.size == entry.size_bytes && blake3::Hash::from(h.blake3).to_hex().as_str() == entry.blob_hash;
                                            if ok { verified.insert(p, h.blake3); }
                                            ok
                                        })
                                    })
                                };
                                let verify_on_disk_consistent = |flock: &crate::shm_cache::PublishFlockGuard| -> Result<Option<ModuleArtifactTierDigests>> {
                                    verify_cas_outputs_on_disk_consistent(flock, node, target_root, &checked_outputs, max_lakefile_mtime, allow_shm_hash)
                                };
                                let mut materialized_freshly = false;
                                let mut reacquired_flock = false;
                                let mut fast_verified_tiers: Option<ModuleArtifactTierDigests> = None;
                                if !preserve_lake && cas_trace_log.is_some() && cas_csimp_obs.is_some() {
                                    fast_verified_tiers = verify_on_disk_consistent(&_flock_guard)?;
                                    if fast_verified_tiers.is_none() {
                                        drop(_flock_guard);
                                        reacquired_flock = true;
                                        _flock_guard = acquire_publish_flock_mode(&node.pkg_root, true, preserve_lake)?;
                                        fast_verified_tiers = verify_on_disk_consistent(&_flock_guard)?;
                                        if fast_verified_tiers.is_none() {
                                            materialized_freshly = true;
                                            let preserve_c_obj = node.needs_c && outputs.iter().find(|e| e.kind == "c").is_some_and(|c_entry| {
                                                hash_single_artifact_file_cached(&node.c_path, false, allow_shm_hash)
                                                    .is_ok_and(|h| h.stat.size == c_entry.size_bytes && blake3::Hash::from(h.blake3).to_hex().as_str() == c_entry.blob_hash)
                                            });
                                            wipe_existing_module_artifacts_except(node, preserve_c_obj, &expected_set)?;
                                            if slean_backend_active {
                                                write_ephemeral_sidecar_atomic(&node.olean_path.with_extension("turbo_slean_untrusted"), b"1\n")?;
                                            }
                                            shared_exp_memo.remove(&(mod_name.clone(), false));
                                            shared_exp_memo.remove(&(mod_name.clone(), true));
                                            match store.materialize_into_worktree(target_root, &project_name, &checked_outputs) {
                                                Ok(_) => {
                                                    if let Some(limit) = max_lakefile_mtime { crate::db::refresh_artifact(&node.pkg_root, &node.olean_path, limit)?; }
                                                    if !node.needs_c { crate::db::remove_artifact(&node.pkg_root, &node.c_path)?; }
                                                }
                                                Err(_e) if local_pair_opt.is_some() => { cas_trace_log = None; }
                                                Err(e) => return Err(e),
                                            }
                                        }
                                    }
                                }
                                if (materialized_freshly || reacquired_flock) && cas_trace_log.is_some() && local_pair_opt.is_some() {
                                    let _bypass_memo = LocalPolicyHashMemoBypassGuard::enter();
                                    if local_pair(dep_csimp_posture_digest.as_deref(), dep_csimp_posture_observed).as_ref() != local_pair_opt.as_ref() {
                                        cas_trace_log = None; census_cause(&mod_name, "posture_mismatch");
                                    }
                                }
                                let restored = if let (Some(trace_log), Some(csimp_obs)) = (cas_trace_log, cas_csimp_obs) {
                                    if let Some(tiers) = fast_verified_tiers {
                                        Some((tiers, trace_log, csimp_obs))
                                    } else {
                                        _flock_guard.read_consistent(&paths, || {
                                            if preserve_lake { crate::db::reuse_worktree_outputs(target_root, &checked_outputs)?; }
                                            let mut verified = HashMap::with_capacity(checked_outputs.len());
                                            if verify_outputs_into(&mut verified) {
                                                tiers_from_verified(&_flock_guard, &verified).map(|td| Some((td, trace_log, csimp_obs)))
                                            } else {
                                                Ok(None)
                                            }
                                        })?
                                    }
                                } else {
                                    None
                                };
                                if restored.is_none() && !preserve_lake {
                                    wipe_existing_module_artifacts(node)?;
                                    shared_exp_memo.remove(&(mod_name.clone(), false));
                                    shared_exp_memo.remove(&(mod_name.clone(), true));
                                    replay_batch.invalidate_memo();
                                } else if restored.is_some() && !preserve_lake {
                                    let slean_marker = node.olean_path.with_extension("turbo_slean_untrusted");
                                    if slean_backend_active && !slean_marker.is_file() {
                                        if !reacquired_flock {
                                            drop(_flock_guard);
                                            _flock_guard = acquire_publish_flock_mode(&node.pkg_root, true, preserve_lake)?;
                                        }
                                        write_ephemeral_sidecar_atomic(&slean_marker, b"1\n")?;
                                    } else if !slean_backend_active && !kernel_audit && slean_marker.exists() {
                                        if !reacquired_flock {
                                            drop(_flock_guard);
                                            _flock_guard = acquire_publish_flock_mode(&node.pkg_root, true, preserve_lake)?;
                                        }
                                        crate::db::remove_artifact(&node.pkg_root, &slean_marker)?;
                                    }
                                }
                                (restored, materialized_freshly)
                            };
                            if let Some(t) = t_cas_verify {
                                prof_cas_verify_us += t.elapsed().as_micros();
                            }
                            let (cas_restored_dig_opt, materialized_freshly) = cas_restored_dig_opt;
                            census_us(&mod_name, "restore_us", census_restore_t);
                            // Census: the stored blobs refused to restore (corrupt/tampered) —
                            // record it before falling back to compile.
                            if cas_restored_dig_opt.is_none() { census_cause(&mod_name, "corrupt_blob"); }
                            if let Some((cas_tiers, trace_log, cas_csimp_obs)) =
                                cas_restored_dig_opt
                            {
                                if materialized_freshly {
                                    replay_batch.invalidate_memo();
                                    unverified_published_mods.insert(mod_name.clone());
                                }
                                let dig = cas_tiers.full.clone();
                                if let Some(ref obs) = cas_csimp_obs {
                                    probe_csimp_obs.insert(mod_name.clone(), obs.clone());
                                }
                                if !is_untrusted && !shared_lib_local_mods.contains(&mod_name) {
                                    probe_olean_digests.insert(mod_name.clone(), dig.clone());
                                    probe_tier_digests.insert(mod_name.clone(), cas_tiers);
                                    spec_unlocked.insert(mod_name.clone());
                                    warm_spec_tainted.insert(mod_name.clone());
                                    if let Some(deps) = dependents.get(&mod_name) {
                                        for dep_child in deps {
                                            if ext_blocked_mods.contains(dep_child) {
                                                continue;
                                            }
                                            if let Some(sdeg) = spec_in_degree.get_mut(dep_child) {
                                                *sdeg = sdeg.saturating_sub(1);
                                                if *sdeg == 0 && !evaluated_mods.contains(dep_child)
                                                {
                                                    let child_ok = dag
                                                        .nodes
                                                        .get(dep_child)
                                                        .is_some_and(|cn| {
                                                            compute_module_raw_import_dynlibs(
                                                                &dag, cn,
                                                            )
                                                            .iter()
                                                            .all(|dp| dp.is_file())
                                                        });
                                                    if child_ok {
                                                        ready_to_evaluate
                                                            .push_back(dep_child.clone());
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                                pending_audit_meta.insert(
                                    mod_name.clone(),
                                    PendingAuditOrigin::CasRestored {
                                        dig,
                                        mod_key,
                                        preserve_lake,
                                        materialized_freshly,
                                        allow_sidecar_shm,
                                        trace_log,
                                        csimp_obs: cas_csimp_obs,
                                        csimp_posture_key: dep_csimp_posture_digest,
                                    },
                                );
                                pending_audit_queue.push_back(mod_name);
                                return Ok(());
                            }
                            if adopt_only_enabled() {
                                anyhow::bail!("replay-only ingest (`--no-compile`) refused to compile `{}` (`{}`): invalid CAS artifacts", mod_name, node.src_path.display());
                            }
                            let can_spec_compile = !is_untrusted
                                && !preserve_lake
                                && !node
                                    .direct_dag_deps
                                    .iter()
                                    .any(|d| warm_spec_tainted.contains(d));
                            if !verified_ready && !can_spec_compile {
                                evaluated_mods.remove(&mod_name);
                                parked_for_compile.insert(mod_name);
                                return Ok(());
                            }
                            if preserve_lake {
                                return Err(read_only_package_rebuild_error(
                                    &canon_dir,
                                    node,
                                    "rebuilding invalid CAS outputs for",
                                ));
                            }
                        } else {
                            if !is_untrusted
                                && !node_has_elab_host_effects
                                && (!slean_backend_active || kernel_audit)
                            {
                                let wait_for_import_sidecars = !kernel_audit
                                    && !verified_ready
                                    && node.olean_path.with_extension("trace").is_file();
                                if wait_for_import_sidecars {
                                    evaluated_mods.remove(&mod_name);
                                    parked_for_compile.insert(mod_name);
                                    return Ok(());
                                }
                                let warm_opt = {
                                    let (active_digests, active_tiers) = if verified_ready {
                                        (&olean_digests, &tier_digests)
                                    } else {
                                        (&probe_olean_digests, &probe_tier_digests)
                                    };
                                    probe_warm_on_disk_module_candidate(
                                        &cfg,
                                        &dag,
                                        node,
                                        preserve_lake,
                                        active_digests,
                                        active_tiers,
                                        &raw_imp_dynlibs,
                                        &mut shared_exp_memo,
                                        &mut probe_manifest_cache,
                                        cached_ws_inputs_digest.as_deref(),
                                        !kernel_audit,
                                    )
                                };
                                if let Some(warm_dig) = warm_opt {
                                    if !shared_lib_local_mods.contains(&mod_name) {
                                        if let Ok(warm_tiers) =
                                            compute_module_artifact_tier_digests_with_policy(
                                                &node.olean_path,
                                                preserve_lake,
                                            )
                                            .and_then(
                                                |td| {
                                                    anyhow::ensure!(
                                                        td.full == warm_dig,
                                                        "warm tier digest mismatch"
                                                    );
                                                    Ok(td)
                                                },
                                            )
                                        {
                                            probe_olean_digests
                                                .insert(mod_name.clone(), warm_dig.clone());
                                            probe_tier_digests.insert(mod_name.clone(), warm_tiers);
                                            spec_unlocked.insert(mod_name.clone());
                                            warm_spec_tainted.insert(mod_name.clone());
                                            if let Some(deps) = dependents.get(&mod_name) {
                                                for dep_child in deps {
                                                    if ext_blocked_mods.contains(dep_child) {
                                                        continue;
                                                    }
                                                    if let Some(sdeg) =
                                                        spec_in_degree.get_mut(dep_child)
                                                    {
                                                        *sdeg = sdeg.saturating_sub(1);
                                                        if *sdeg == 0
                                                            && !evaluated_mods.contains(dep_child)
                                                        {
                                                            let child_ok = dag
                                                                .nodes
                                                                .get(dep_child)
                                                                .is_some_and(|cn| {
                                                                    compute_module_raw_import_dynlibs(
                                                                        &dag, cn,
                                                                    )
                                                                    .iter()
                                                                    .all(|dp| dp.is_file())
                                                                });
                                                            if child_ok {
                                                                ready_to_evaluate
                                                                    .push_back(dep_child.clone());
                                                            }
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                    pending_audit_meta.insert(
                                        mod_name.clone(),
                                        PendingAuditOrigin::WarmAdopted {
                                            dig: warm_dig,
                                            mod_key,
                                        },
                                    );
                                    record_scheduler_test_event(
                                        "warm_adopted",
                                        std::slice::from_ref(&mod_name),
                                    );
                                    pending_audit_queue.push_back(mod_name);
                                    return Ok(());
                                }
                            }
                            if adopt_only_enabled() {
                                anyhow::bail!("replay-only ingest (`--no-compile`) refused to compile `{}` (`{}`): missing, stale, or incompatible prebuilt artifacts (pass `--allow-compile` to compile missing modules)", mod_name, node.src_path.display());
                            }
                            let can_spec_compile = !is_untrusted
                                && !preserve_lake
                                && !node
                                    .direct_dag_deps
                                    .iter()
                                    .any(|d| warm_spec_tainted.contains(d));
                            if !verified_ready && !can_spec_compile {
                                evaluated_mods.remove(&mod_name);
                                parked_for_compile.insert(mod_name);
                                return Ok(());
                            }
                            if preserve_lake {
                                return Err(read_only_package_rebuild_error(
                                    &canon_dir,
                                    node,
                                    "compiling uncached module",
                                ));
                            }
                            wipe_node_locked(node, preserve_lake)?;
                            shared_exp_memo.remove(&(mod_name.clone(), false));
                            shared_exp_memo.remove(&(mod_name.clone(), true));
                        }
                        // Census-only read-only miss metadata, probed only once the module is
                        // committed to compiling: remote pulls and warm-on-disk adoption above
                        // may still resolve the miss, so a resolved `cas`/`up_to_date` module
                        // keeps an empty cause list (primary = "hit") and no stale miss causes.
                        if !had_cas_hit && !node_has_elab_host_effects && census_enabled() {
                            let probe_t = Instant::now();
                            if let Some(reason) = store.probe_action_miss_reason(&mod_key, trust_domain) { census_cause(&mod_name, reason); }
                            if let Some(reason) = fallback_c_key_opt.as_deref().and_then(|c_key| store.probe_action_miss_reason(c_key, trust_domain)) { census_cause(&mod_name, reason); }
                            census_us(&mod_name, "probe_us", probe_t);
                        }
                        let prio = priorities[&mod_name];
                        compile_keys.insert(mod_name.clone(), mod_key);
                        pre_compile_local_pairs.insert(mod_name.clone(), local_pair_opt.clone());
                        ready_compile_heap.push((prio, Reverse(mod_name)));
                        Ok(())
                    })();
                    if let Err(e) = eval_res {
                        fatal_err = Some(e);
                        break;
                    }
                }
            }

            if fatal_err.is_none() {
                while in_flight_compiles < max_jobs {
                    // W2-RSS: resource-aware admission — gate each dispatch on the calibrated
                    // anon reservation budget, the PSI pressure veto and the absolute remaining
                    // cgroup capacity before popping. The first job (`active == 0`) is always
                    // admitted, so a deferral can never deadlock the build: a finishing worker
                    // re-runs this loop. Kill-switched entirely: `TURBO_LEAN_RSS_SCHED=0`
                    // performs zero estimation work (no metadata reads, no /proc probes).
                    let (mut next_est_mb, mut next_from_history) = (0, false);
                    let mut admitted_in_ledger: Option<(String, u64)> = None;
                    if rss_sched {
                        let next_mod = match ready_compile_heap.peek() { Some((_, Reverse(m))) => m.clone(), None => break };
                        if !compile_keys.contains_key(&next_mod) {
                            let _ = ready_compile_heap.pop();
                            continue;
                        }
                        let epoch = module_epoch.get(&next_mod).copied().unwrap_or(0);
                        let historical_mb = crate::shm_cache::read_module_peak_rss_mb(&canon_dir, &next_mod);
                        let (src_bytes, imports) = dag.nodes.get(&next_mod).map_or((0, 0), |n| (fs::metadata(&n.src_path).map(|m| m.len()).unwrap_or(0), n.direct_dag_deps.len()));
                        next_est_mb = rss_admission.module_estimate_mb(historical_mb, src_bytes, imports);
                        next_from_history = historical_mb.is_some();
                        let (live_mb, psi) = (rss_anon_budget_mb.is_some().then(w2_rss_live_memory_mb).flatten(), rss_sched.then(crate::zygote::memory_pressure_some_avg10).flatten());
                        let cg_rem = crate::shm_cache::cgroup_hierarchical_memory_remaining_mb();
                        let host_avail = (rss_anon_budget_mb.is_none() && cg_rem.is_none() && crate::shm_cache::machine_anon_ledger_enabled()).then(crate::shm_cache::host_mem_available_mb).flatten();
                        // Atomic check-and-reserve under the exclusive SHM ledger flock (F1/R1).
                        let cur_res = rss_admission.reserved_total_mb();
                        let admitted = match crate::shm_cache::transact_compile_anon_ledger(|peer_reserved_mb| {
                            let ok = rss_admission.admit_machine_wide(in_flight_compiles, next_est_mb, live_mb, psi, rss_anon_budget_mb, cg_rem, peer_reserved_mb, host_avail);
                            let next_total = if ok { cur_res.saturating_add(next_est_mb) } else { cur_res };
                            (next_total, ok)
                        }) {
                            crate::shm_cache::CompileAnonTxnResult::Committed(ok)
                            | crate::shm_cache::CompileAnonTxnResult::Disabled(ok) => ok,
                            crate::shm_cache::CompileAnonTxnResult::PreDecideDegraded(ok)
                            | crate::shm_cache::CompileAnonTxnResult::PublishFailed(ok) => ok && in_flight_compiles == 0,
                        };
                        if !admitted { break; }
                        rss_admission.reserve(&next_mod, epoch, next_est_mb, next_from_history);
                        admitted_in_ledger = Some((next_mod, epoch));
                    }
                    let rollback_reserved = |adm: &mut RssAdmissionState, slot: &Option<(String, u64)>| {
                        if let Some((ref m, ep)) = *slot {
                            let _ = adm.retire(m, ep);
                            let _ = crate::shm_cache::sync_compile_anon_ledger_mb(adm.reserved_total_mb());
                        }
                    };
                    let Some((prio, Reverse(mod_name))) = ready_compile_heap.pop() else {
                        rollback_reserved(&mut rss_admission, &admitted_in_ledger);
                        break;
                    };
                    let Some(mod_key) = compile_keys.remove(&mod_name) else {
                        // Entry was invalidated/rolled back while queued in `ready_compile_heap`.
                        rollback_reserved(&mut rss_admission, &admitted_in_ledger);
                        continue;
                    };
                    let epoch = module_epoch.get(&mod_name).copied().unwrap_or(0);
                    if let Some(node) = dag
                        .nodes
                        .get(&mod_name)
                        .filter(|n| preserve_project || package_is_read_only(&canon_dir, &n.pkg_root))
                    {
                        rollback_reserved(&mut rss_admission, &admitted_in_ledger);
                        fatal_err = Some(read_only_package_rebuild_error(
                            &canon_dir,
                            node,
                            "compiling",
                        ));
                        break;
                    }
                    if !cfg.lean_bin.is_file() {
                        rollback_reserved(&mut rss_admission, &admitted_in_ledger);
                        fatal_err = Some(anyhow::anyhow!(
                            "Cannot compile uncached Lean module `{}` for {} because no `lean` compiler binary is installed on this host (requested toolchain `{}`)",
                            mod_name,
                            project_dir.display(),
                            cfg.toolchain
                        ));
                        break;
                    }
                    if is_untrusted && bwrap_bin.is_none() {
                        rollback_reserved(&mut rss_admission, &admitted_in_ledger);
                        fatal_err = Some(anyhow::anyhow!(
                            "Untrusted module compilation requires a working bubblewrap (`bwrap`) sandbox: fail-closed sandbox gate"
                        ));
                        break;
                    }
                    record_scheduler_test_event(
                        "compile_dispatch",
                        std::slice::from_ref(&mod_name),
                    );
                    if profile_phases {
                        eprintln!(
                            "[turbo-lean][profile] compile_dispatch: {} (elapsed={}ms)",
                            mod_name,
                            t_total.elapsed().as_millis()
                        );
                    }
                    unverified_published_mods.insert(mod_name.clone());
                    let active_workers = (in_flight_compiles + 1 + ready_compile_heap.len())
                        .min(compile_pool_size)
                        .max(1);
                    let next_prio = ready_compile_heap.peek().map_or(0, |(priority, _)| priority.1);
                    let is_critical_path =
                        in_flight_compiles == 0 || ready_compile_heap.is_empty() || prio.1 > next_prio;
                    if !sent_zygote_prewarm {
                        sent_zygote_prewarm = true;
                        let mut guard = audit_work_queue.lock().unwrap_or_else(|e| e.into_inner());
                        guard.push_front(AuditWorkerJob::PrewarmZygote);
                        drop(guard);
                        audit_work_cv.notify_one();
                    }
                    if rss_sched && admitted_in_ledger.is_none() {
                        rss_admission.reserve(&mod_name, epoch, next_est_mb, next_from_history);
                        let _ = crate::shm_cache::sync_compile_anon_ledger_mb(rss_admission.reserved_total_mb());
                    }
                    {
                        let mut guard =
                            compile_work_queue.lock().unwrap_or_else(|e| e.into_inner());
                        let allow_done_shortcut = !inflight_woken.contains(&(mod_name.clone(), epoch));
                        guard.push_back((
                            mod_name,
                            mod_key,
                            epoch,
                            active_workers,
                            is_critical_path,
                            prio.1,
                            allow_done_shortcut,
                        ));
                    }
                    compile_work_cv.notify_one();
                    in_flight_compiles += 1;
                }
            }

            if !kernel_audit && fatal_err.is_none() && !pending_audit_queue.is_empty() {
                let mut fast_local_outcomes: AuditBatchWorkerOutcome =
                    HashMap::with_capacity(pending_audit_queue.len());
                let mut fast_local_batch_names = Vec::with_capacity(pending_audit_queue.len());
                while let Some(m) = pending_audit_queue.pop_front() {
                    let dig = match pending_audit_meta.get(&m) {
                        Some(
                            PendingAuditOrigin::CasRestored { dig, .. }
                            | PendingAuditOrigin::WarmAdopted { dig, .. }
                            | PendingAuditOrigin::Compiled { dig, .. },
                        ) => dig.clone(),
                        None => continue,
                    };
                    fast_local_outcomes.insert(
                        m.clone(),
                        (Ok(()), Some(ModuleAuditAuthority::FastLocalUnaudited(dig))),
                    );
                    let ep = module_epoch.get(&m).copied().unwrap_or(0);
                    fast_local_batch_names.push((m, ep));
                }
                if !fast_local_batch_names.is_empty() {
                    in_flight_audits += 1;
                    let _ = result_tx.send(SchedulerEvent::AuditBatchFinished {
                        batch_mods: fast_local_batch_names,
                        res: Ok(AuditBatchWorkerResult {
                            outcomes: fast_local_outcomes,
                            csimp_observations: HashMap::new(),
                        }),
                    });
                }
            }

            while kernel_audit
                && fatal_err.is_none()
                && in_flight_audits < audit_pool_size
                && !pending_audit_queue.is_empty()
            {
                let batch_limit = match explicit_audit_batch_cfg {
                    Some(sz) => sz,
                    None => adaptive_scheduler_audit_batch_size(
                        pending_audit_queue.len(),
                        ready_compile_heap.len(),
                        in_flight_compiles,
                        compile_pool_size,
                        is_untrusted,
                    ),
                };
                let mut batch_mods = Vec::with_capacity(pending_audit_queue.len().min(batch_limit));
                let mut fast_verified_mods: Vec<(
                    String,
                    VerifiedFastStoreAuthority,
                    crate::kernel::CompiledModuleCsimpObservation,
                )> = Vec::new();
                let mut deferred_for_deps = Vec::new();
                while batch_mods.len() < batch_limit {
                    let Some(m) = pending_audit_queue.pop_front() else {
                        break;
                    };
                    if let Some(node) = dag.nodes.get(&m) {
                        let missing_dep_olean = node
                            .direct_dag_deps
                            .iter()
                            .any(|d| dag.nodes.get(d).is_some_and(|dn| !dn.olean_path.is_file()));
                        if missing_dep_olean {
                            deferred_for_deps.push(m);
                            continue;
                        }
                    }
                    if !is_untrusted && explicit_audit_batch_cfg.is_none() {
                        let expected_origin_dig_and_obs = match pending_audit_meta.get(&m) {
                            Some(PendingAuditOrigin::CasRestored {
                                dig,
                                csimp_obs: Some(obs),
                                ..
                            }) => Some((dig.clone(), obs.clone())),
                            Some(PendingAuditOrigin::WarmAdopted { dig, .. }) => {
                                let action_key =
                                    crate::zygote::csimp_observation_cache_action_key(dig);
                                store
                                    .get_cached_action(&action_key, trust_domain)
                                    .ok()
                                    .flatten()
                                    .and_then(|outs| {
                                        crate::zygote::read_cached_csimp_posture_blob(store, &outs)
                                            .ok()
                                            .flatten()
                                    })
                                    .map(|obs| (dig.clone(), obs))
                            }
                            _ => None,
                        };
                        if let (Some((expected_dig, cached_obs)), Some(node)) =
                            (expected_origin_dig_and_obs, dag.nodes.get(&m))
                        {
                            let preserve_lake = preserve_project
                                || package_is_read_only(&canon_dir, &node.pkg_root);
                            let pre_dig = replay_batch
                                .audit_artifact_set_digest(&node.olean_path, preserve_lake)
                                .ok();
                            let pre_dig_ok = pre_dig.as_deref() == Some(expected_dig.as_str());
                            let fast_auth_opt = if pre_dig_ok {
                                let binds_policy =
                                    replay_batch.is_root_module_olean(&node.olean_path);
                                if node.is_root_pkg || crate::splitter::module_has_allowed_ffi(&m) {
                                    replay_batch.verify_audited_in_store_authority(
                                        store,
                                        &cfg,
                                        &m,
                                        &node.olean_path,
                                        binds_policy,
                                        expected_dig.clone(),
                                    )
                                } else {
                                    replay_batch.verify_replayed_in_store_authority(
                                        store,
                                        &cfg,
                                        &m,
                                        &node.olean_path,
                                        binds_policy,
                                        expected_dig.clone(),
                                    )
                                }
                            } else {
                                None
                            };
                            if let Some(fast_auth) = fast_auth_opt {
                                // The file was just digested above and authority verification re-stats
                                // it. Recompute only when that stat moved; a same-stat hit is the same
                                // bytes, not a skipped check.
                                let post_dig_ok = replay_batch
                                    .artifact_digest_if_stat_unchanged(
                                        &node.olean_path,
                                        preserve_lake,
                                        pre_dig.as_deref(),
                                    )
                                    .as_deref()
                                    == Some(expected_dig.as_str())
                                    && replay_batch.verify_fast_store_authority(&fast_auth);
                                if post_dig_ok {
                                    fast_verified_mods.push((m, fast_auth, cached_obs));
                                    continue;
                                }
                            }
                        }
                    }
                    batch_mods.push(m);
                }
                let only_deferred = batch_mods.is_empty() && fast_verified_mods.is_empty();
                for dm in deferred_for_deps {
                    pending_audit_queue.push_back(dm);
                }
                if !fast_verified_mods.is_empty() {
                    if profile_phases {
                        eprintln!(
                            "[turbo-lean][profile] audit_fast_store_hit: n={} (elapsed={}ms)",
                            fast_verified_mods.len(),
                            t_total.elapsed().as_millis()
                        );
                    }
                    let mut fast_outcomes: AuditBatchWorkerOutcome =
                        HashMap::with_capacity(fast_verified_mods.len());
                    let mut fast_csimp_obs = HashMap::with_capacity(fast_verified_mods.len());
                    let mut fast_batch_names = Vec::with_capacity(fast_verified_mods.len());
                    for (m, fast_auth, obs) in fast_verified_mods {
                        let raw: Vec<String> = obs
                            .entries
                            .iter()
                            .map(|e| match &e.scope {
                                Some(s) => format!("scoped:{s}:{}->{}:{}", e.from, e.to, e.theorem),
                                None => format!("global:{}->{}:{}", e.from, e.to, e.theorem),
                            })
                            .collect();
                        fast_outcomes.insert(
                            m.clone(),
                            (Ok(()), Some(ModuleAuditAuthority::FastStore(fast_auth))),
                        );
                        fast_csimp_obs.insert(m.clone(), (obs, raw));
                        let ep = module_epoch.get(&m).copied().unwrap_or(0);
                        fast_batch_names.push((m, ep));
                    }
                    in_flight_audits += 1;
                    let _ = result_tx.send(SchedulerEvent::AuditBatchFinished {
                        batch_mods: fast_batch_names,
                        res: Ok(AuditBatchWorkerResult {
                            outcomes: fast_outcomes,
                            csimp_observations: fast_csimp_obs,
                        }),
                    });
                }
                    if !batch_mods.is_empty() {
                    if profile_phases {
                        eprintln!(
                            "[turbo-lean][profile] audit_dispatch: n={} (elapsed={}ms)",
                            batch_mods.len(),
                            t_total.elapsed().as_millis()
                        );
                    }
                    {
                        let batch_with_epochs: Vec<(String, u64)> = batch_mods
                            .into_iter()
                            .map(|m| {
                                let ep = module_epoch.get(&m).copied().unwrap_or(0);
                                (m, ep)
                            })
                            .collect();
                        let mut guard = audit_work_queue.lock().unwrap_or_else(|e| e.into_inner());
                        guard.push_back(AuditWorkerJob::Batch(batch_with_epochs));
                    }
                    audit_work_cv.notify_one();
                    in_flight_audits += 1;
                } else if only_deferred {
                    break;
                }
            }

            if fatal_err.is_some() {
                compile_cancel.store(true, Ordering::SeqCst);
                ready_to_evaluate.clear();
                ready_compile_heap.clear();
                compile_keys.clear();
                pre_compile_local_pairs.clear();
                pending_audit_queue.clear();
                {
                    // R2: Retire ONLY discarded queued compile jobs; retain active worker reservations
                    // in `rss_admission.reserved` and the published ledger until `CompileFinished` arrives.
                    let mut guard = compile_work_queue.lock().unwrap_or_else(|e| e.into_inner());
                    let dropped = rss_admission.drain_queued_compiles(&mut guard);
                    in_flight_compiles = in_flight_compiles.saturating_sub(dropped);
                    drop(guard);
                    if rss_sched && dropped > 0 {
                        let _ = crate::shm_cache::sync_compile_anon_ledger_mb(rss_admission.reserved_total_mb());
                    }
                }
                {
                    let mut guard = audit_work_queue.lock().unwrap_or_else(|e| e.into_inner());
                    let dropped =                     guard
                        .iter()
                        .filter(|j| matches!(j, AuditWorkerJob::Batch(_)))
                        .count();
                    guard.clear();
                    in_flight_audits = in_flight_audits.saturating_sub(dropped);
                }
            }

            let all_idle = in_flight_compiles == 0
                && in_flight_audits == 0
                && in_flight_cas == 0
                && !in_flight_ext_replay
                && (fatal_err.is_some()
                    || (ready_to_evaluate.is_empty()
                        && ready_compile_heap.is_empty()
                        && pending_audit_queue.is_empty()));
            if all_idle {
                break;
            }

            let ev = if !pending_cas_commits.is_empty() && !active_inflight_leases.is_empty() {
                match event_rx.recv_timeout(std::time::Duration::from_millis(10)) {
                    Ok(ev) => ev,
                    Err(std::sync::mpsc::RecvTimeoutError::Timeout) => {
                        if pending_cas_commits.iter().any(|p| {
                            active_inflight_leases
                                .get(&p.mod_name)
                                .is_some_and(InflightModuleLease::has_waiter)
                        }) {
                            pending_cas_bytes = 0;
                            let flushed: Vec<String> =
                                pending_cas_commits.iter().map(|p| p.mod_name.clone()).collect();
                            if let Err(e) = flush_pending(
                                store,
                                std::mem::take(&mut pending_cas_commits),
                                &mut remote_manifest_cache,
                            ) {
                                fatal_err = Some(e);
                                for m in flushed {
                                    active_inflight_leases.remove(&m);
                                }
                            } else {
                                for m in flushed {
                                    if let Some(l) = active_inflight_leases.remove(&m) {
                                        l.mark_committed();
                                    }
                                }
                            }
                        }
                        continue;
                    }
                    Err(std::sync::mpsc::RecvTimeoutError::Disconnected) => {
                        if fatal_err.is_none() {
                            fatal_err = Some(anyhow::anyhow!(
                                "Native scheduler worker event channel closed prematurely"
                            ));
                        }
                        break;
                    }
                }
            } else {
                match event_rx.recv() {
                    Ok(ev) => ev,
                    Err(_) => {
                        if fatal_err.is_none() {
                            fatal_err = Some(anyhow::anyhow!(
                                "Native scheduler worker event channel closed prematurely"
                            ));
                        }
                        break;
                    }
                }
            };

            match ev {
                SchedulerEvent::InflightPeerReady { mod_name, epoch } => {
                    in_flight_compiles = in_flight_compiles.saturating_sub(1);
                    if rss_sched {
                        let epoch_current =
                            module_epoch.get(&mod_name).copied().unwrap_or(0) == epoch;
                        let _ = rss_admission.complete_result(
                            &mod_name,
                            epoch,
                            epoch_current,
                            false,
                            None,
                        );
                    }
                    if fatal_err.is_some()
                        || module_epoch.get(&mod_name).copied().unwrap_or(0) != epoch
                    {
                        continue;
                    }
                    inflight_woken.insert((mod_name.clone(), epoch));
                    unverified_published_mods.remove(&mod_name);
                    compile_keys.remove(&mod_name);
                    evaluated_mods.remove(&mod_name);
                    ready_to_evaluate.push_front(mod_name);
                }
                SchedulerEvent::CompileFinished {
                    mod_name,
                    mod_key,
                    epoch,
                    res,
                    peak_rss_kib,
                    inflight_lease,
                } => {
                    if res.is_ok()
                        && fatal_err.is_none()
                        && module_epoch.get(&mod_name).copied().unwrap_or(0) == epoch
                    {
                        if let Some(lease) = inflight_lease {
                            active_inflight_leases.insert(mod_name.clone(), lease);
                        }
                    } else {
                        drop(inflight_lease);
                        active_inflight_leases.remove(&mod_name);
                    }
                    in_flight_compiles = in_flight_compiles.saturating_sub(1);
                    if rss_sched {
                        // W2-RSS P1#3/P2#2 (Astra fix 4): unconditionally release THIS
                        // generation's reservation — a stale-epoch or duplicate completion can
                        // neither release nor clobber a newer epoch's reservation, and a
                        // ROLLED-BACK generation finishing successfully retires without
                        // touching calibration — then fold the peak into the online estimator
                        // and persist the advisory receipt ONLY for a successful, non-fatal,
                        // current-epoch, reserved completion.
                        let epoch_current = module_epoch.get(&mod_name).copied().unwrap_or(0) == epoch;
                        if let Some(kib) = rss_admission.complete_result(&mod_name, epoch, epoch_current, res.is_ok() && fatal_err.is_none(), peak_rss_kib) {
                            crate::shm_cache::record_module_peak_rss_kib(&canon_dir, &mod_name, kib);
                        }
                        let _ = crate::shm_cache::sync_compile_anon_ledger_mb(rss_admission.reserved_total_mb());
                    }
                    if fatal_err.is_some() {
                        continue;
                    }
                    if module_epoch.get(&mod_name).copied().unwrap_or(0) != epoch {
                        // Discard stale compile completed after `mod_name` was rolled back so it
                        // never republishes artifacts, re-inserts into `spec_unlocked`, or
                        // double-decrements `spec_in_degree`.
                        continue;
                    }
                    match res {
                        Ok(staged) => {
                            let node = dag.nodes.get(&mod_name).expect("compiled module in dag");
                            match publish_staged_module_compile_output(node, staged) {
                                Ok((dur_ms, stdout_str, dig)) => {
                                    shared_exp_memo.remove(&(mod_name.clone(), false));
                                    shared_exp_memo.remove(&(mod_name.clone(), true));
                                    replay_batch.invalidate_memo();
                                    unverified_published_mods.insert(mod_name.clone());
                                    // Trusted-mode speculative compile unlock: allow dependents to
                                    // start evaluating/compiling immediately after atomic publish
                                    // (locks already dropped) while keeping topological acceptance,
                                    // CAS commit, sidecars, and manifest strictly gated on audit.
                                    let preserve_lake = preserve_project
                                        || package_is_read_only(&canon_dir, &node.pkg_root);
                                    if !is_untrusted
                                        && !preserve_lake
                                        && !shared_lib_local_mods.contains(&mod_name)
                                    {
                                        if let Ok(compiled_tiers) =
                                            compute_module_artifact_tier_digests_with_policy(
                                                &node.olean_path,
                                                preserve_lake,
                                            )
                                            .and_then(|td| {
                                                anyhow::ensure!(
                                                    td.full == dig,
                                                    "compiled tier digest mismatch"
                                                );
                                                Ok(td)
                                            })
                                        {
                                            probe_olean_digests
                                                .insert(mod_name.clone(), dig.clone());
                                            probe_tier_digests
                                                .insert(mod_name.clone(), compiled_tiers);
                                            spec_unlocked.insert(mod_name.clone());
                                            if node
                                                .direct_dag_deps
                                                .iter()
                                                .any(|d| warm_spec_tainted.contains(d))
                                            {
                                                warm_spec_tainted.insert(mod_name.clone());
                                            }
                                            if let Some(deps) = dependents.get(&mod_name) {
                                                for dep_child in deps {
                                                    if ext_blocked_mods.contains(dep_child) {
                                                        continue;
                                                    }
                                                    if let Some(sdeg) =
                                                        spec_in_degree.get_mut(dep_child)
                                                    {
                                                        *sdeg = sdeg.saturating_sub(1);
                                                        if *sdeg == 0
                                                            && !evaluated_mods.contains(dep_child)
                                                        {
                                                            let child_ok = dag
                                                                .nodes
                                                                .get(dep_child)
                                                                .is_some_and(|cn| {
                                                                    compute_module_raw_import_dynlibs(
                                                                        &dag, cn,
                                                                    )
                                                                    .iter()
                                                                    .all(|dp| dp.is_file())
                                                                });
                                                            if child_ok {
                                                                ready_to_evaluate
                                                                    .push_back(dep_child.clone());
                                                            }
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                    pending_audit_meta.insert(
                                        mod_name.clone(),
                                        PendingAuditOrigin::Compiled {
                                            dig,
                                            mod_key,
                                            dur_ms,
                                            stdout_str,
                                            local_pair: pre_compile_local_pairs.remove(&mod_name).flatten(),
                                        },
                                    );
                                    pending_audit_queue.push_back(mod_name);
                                }
                                Err(e) => {
                                    census_update(&mod_name, serde_json::json!({"outcome": "failed"}));
                                    fatal_err = Some(e);
                                }
                            }
                        }
                        Err(e) => {
                            fatal_err = Some(e);
                        }
                    }
                }
                SchedulerEvent::AuditBatchFinished { batch_mods, res } => {
                    in_flight_audits = in_flight_audits.saturating_sub(1);
                    if fatal_err.is_some() {
                        continue;
                    }
                    let active_batch_mods: HashSet<String> = batch_mods
                        .iter()
                        .filter(|(m, ep)| module_epoch.get(m).copied().unwrap_or(0) == *ep)
                        .map(|(m, _)| m.clone())
                        .collect();
                    let mut per_mod_outcomes = match res {
                        Ok(batch_res) => {
                            for (m, obs_pair) in batch_res.csimp_observations {
                                if !dag.nodes.contains_key(&m) {
                                    compiled_csimp_obs.insert(m.clone(), obs_pair.0.clone());
                                    probe_csimp_obs.insert(m.clone(), obs_pair.0);
                                } else if active_batch_mods.contains(&m) {
                                    pending_csimp_obs.insert(m, obs_pair);
                                }
                            }
                            batch_res.outcomes
                        }
                        Err(e) => {
                            for (m, _) in &batch_mods {
                                active_inflight_leases.remove(m);
                            }
                            fatal_err = Some(e);
                            continue;
                        }
                    };
                    if let Err(e) = validate_materialized_artifacts(&cfg) {
                        fatal_err = Some(e);
                        continue;
                    }
                    let mut finalize_queue: VecDeque<(String, PerModuleAuditOutcome)> =
                        VecDeque::with_capacity(batch_mods.len());
                    for (mod_name, ep) in batch_mods {
                        if module_epoch.get(&mod_name).copied().unwrap_or(0) != ep
                            || !pending_audit_meta.contains_key(&mod_name)
                        {
                            continue;
                        }
                        let mod_outcome = per_mod_outcomes.remove(&mod_name).unwrap_or_else(|| {
                            (
                                Err(anyhow::anyhow!(
                                    "Missing per-module audit outcome for `{}`",
                                    mod_name
                                )),
                                None,
                            )
                        });
                        if in_degree.get(&mod_name).copied().unwrap_or(0) == 0 {
                            finalize_queue.push_back((mod_name, mod_outcome));
                        } else {
                            audited_waiting_ancestors.insert(mod_name, mod_outcome);
                        }
                    }
                    let mut pending_snap_records: Vec<(
                        usize,
                        std::sync::Arc<crate::zygote::ClosureSnapshot>,
                        Vec<String>,
                        Vec<String>,
                    )> = Vec::new();
                    // W2-PARALLEL-RESTORE: finalize in drain-batches so waiting-ancestor modules
                    // pushed mid-loop by `module_accepted` join the next wave. Per batch, only a
                    // fully accepted CAS-restored module — clean audit result, verified
                    // dependency posture, authority digest still matching the CAS digest, and a
                    // package that may take sidecar writes — is admitted to the parallel
                    // sidecar-emission wave: its worker recomputes the post-audit artifact-set
                    // digest and writes the Lake `.hash`/`.trace` sidecars + `setup.json` only
                    // while that digest still matches. The in-process `PUBLISH_LOCK` plus ONE
                    // exclusive per-package flock per package (acquired in sorted `pkg_root`
                    // order, deadlock-free) are held around the whole wave, matching the serial
                    // writer. Every scheduler-state mutation stays in the serial loop below,
                    // which re-runs the exact inline emission for any module whose parallel
                    // attempt failed — byte-identical outputs, fail-closed on worker error or
                    // the `TURBO_LEAN_PARALLEL_RESTORE=0` kill-switch.
                    'w2_fin: while !finalize_queue.is_empty() {
                    let w2_batch: Vec<(String, PerModuleAuditOutcome)> =
                        finalize_queue.drain(..).collect();
                    let mut w2_finalize_pre: HashMap<String, Result<String, anyhow::Error>> =
                        HashMap::new();
                    if w2_parallel_restore_enabled() && !slean_backend_active && w2_batch.len() > 1 {
                        let w2_wave: Vec<(String, String, Vec<serde_json::Value>)> = {
                            let mut jobs = Vec::new();
                            for (m, (mod_audit_res, snap_auth_opt)) in w2_batch.iter() {
                                if mod_audit_res.is_err() {
                                    continue;
                                }
                                let Some(PendingAuditOrigin::CasRestored {
                                    dig,
                                    mod_key: cas_mod_key,
                                    preserve_lake: cas_preserve,
                                    materialized_freshly,
                                    allow_sidecar_shm,
                                    trace_log,
                                    csimp_posture_key,
                                    ..
                                }) = pending_audit_meta.get(m)
                                else {
                                    continue;
                                };
                                if *cas_preserve || !emit_lake_sidecars {
                                    continue;
                                }
                                let Some(node) = dag.nodes.get(m) else {
                                    continue;
                                };
                                if !*materialized_freshly
                                    && *allow_sidecar_shm
                                    && !waived_test_closure(&dag, node)
                                    && !node
                                        .direct_dag_deps
                                        .iter()
                                        .any(|d| mutated_mods.contains(d))
                                    && is_module_sidecars_clean_cached(
                                        node,
                                        &module_setup_json_path(node),
                                        cas_mod_key,
                                        dig,
                                        true,
                                    )
                                {
                                    continue;
                                }
                                if compute_dep_csimp_posture(node, &compiled_csimp_obs).0
                                    != *csimp_posture_key
                                {
                                    continue;
                                }
                                let snap_ok = match snap_auth_opt.as_ref() {
                                    Some(ModuleAuditAuthority::Snapshot((snap, _, _))) => {
                                        crate::zygote::ensure_bound_audit_closure(
                                            snap,
                                            "sched_finalize_verify",
                                        )
                                        .is_ok()
                                            && crate::zygote::snapshot_module_artifact_set_digest(
                                                snap, m,
                                            )
                                            .as_deref()
                                                == Some(dig.as_str())
                                    }
                                    Some(ModuleAuditAuthority::FastStore(fast_auth)) => {
                                        replay_batch.verify_fast_store_authority(fast_auth)
                                            && fast_auth.artifact_digest == *dig
                                    }
                                    Some(ModuleAuditAuthority::FastLocalUnaudited(d)) => {
                                        !kernel_audit && d == dig
                                    }
                                    None => false,
                                };
                                if snap_ok {
                                    jobs.push((m.clone(), dig.clone(), trace_log.clone()));
                                }
                            }
                            jobs
                        };
                        if w2_wave.len() > 1 {
                            let w2_workers = max_jobs.min(8);
                            let shm_scope = crate::shm_cache::ThreadShmScope::capture();
                            // Group by `pkg_root` so at most ONE exclusive package flock is held at
                            // a time (prevents cross-package hard-link flock self-deadlock), and
                            // fall back cleanly to the serial loop on any lock failure (never `?`
                            // out of the scheduler scope past worker shutdown).
                            let mut by_pkg: std::collections::BTreeMap<
                                PathBuf,
                                Vec<(String, String, Vec<serde_json::Value>)>,
                            > = std::collections::BTreeMap::new();
                            for item in w2_wave {
                                if let Some(n) = dag.nodes.get(&item.0) {
                                    by_pkg.entry(n.pkg_root.clone()).or_default().push(item);
                                }
                            }
                            let memo_arc = std::sync::Arc::new(std::sync::Mutex::new(
                                shared_exp_memo.clone(),
                            ));
                            if let Ok(_publish_guard) =
                                PUBLISH_LOCK.get_or_init(|| Mutex::new(())).lock()
                            {
                                for (pkg_root, pkg_jobs) in by_pkg {
                                    if pkg_jobs.len() < 2 {
                                        continue;
                                    }
                                    let Ok(flock) = acquire_publish_flock_mode(&pkg_root, true, false) else {
                                        continue;
                                    };
                                    let w2_run = |idx: usize| {
                                        let (m, dig, trace_log) = &pkg_jobs[idx];
                                        let inner = || -> Result<String> {
                                            let _shm_guard = shm_scope.enter();
                                            let node = dag.nodes.get(m).ok_or_else(|| {
                                                anyhow::anyhow!("restored module `{m}` left the dag")
                                            })?;
                                            let post = compute_olean_artifact_set_digest_locked(
                                                &node.olean_path,
                                                Some(&flock),
                                            )?;
                                            if post == *dig {
                                                let mut memo = memo_arc.lock().map_err(|_| {
                                                    anyhow::anyhow!("wave export memo poisoned")
                                                })?.clone();
                                                write_lake_module_hashes_and_trace_lockless(
                                                    &cfg, &dag, node, dig, Some(&post), true,
                                                    trace_log, &mut memo, &flock,
                                                )?;
                                                if let Ok(mut shared) = memo_arc.lock() {
                                                    shared.extend(memo);
                                                }
                                                write_ephemeral_sidecar_atomic(
                                                    &module_setup_json_path(node),
                                                    &serde_json::to_vec(&build_setup_json(
                                                        &cfg, &dag, node, None, None,
                                                    )?)?,
                                                )?;
                                            }
                                            Ok(post)
                                        };
                                        let res = match std::panic::catch_unwind(
                                            std::panic::AssertUnwindSafe(inner),
                                        ) {
                                            Ok(Ok(post)) => Ok(post),
                                            Ok(Err(e)) => Err(anyhow::anyhow!(
                                                "parallel restore wave worker failed for `{m}`: {e:#}"
                                            )),
                                            Err(_) => Err(anyhow::anyhow!(
                                                "parallel restore wave worker panicked for `{m}`"
                                            )),
                                        };
                                        (m.clone(), res)
                                    };
                                    // Use a 32 MiB stack per worker (4x Linux main thread, 16x Rust
                                    // default) so deep export/setup DAG traversals match or exceed
                                    // serial stack headroom; any spawn failure falls back serially.
                                    let next_idx = std::sync::atomic::AtomicUsize::new(0);
                                    let results_mu = Mutex::new(Vec::with_capacity(pkg_jobs.len()));
                                    std::thread::scope(|scope| {
                                        for _ in 0..w2_workers.min(pkg_jobs.len()) {
                                            let _ = std::thread::Builder::new().name("w2-restore".into()).stack_size(32 * 1024 * 1024).spawn_scoped(scope, || loop {
                                                let idx = next_idx.fetch_add(1, Ordering::Relaxed);
                                                if idx >= pkg_jobs.len() { break; }
                                                let r = w2_run(idx);
                                                if let Ok(mut g) = results_mu.lock() { g.push(r); }
                                            });
                                        }
                                    });
                                    if let Ok(mut w2_results) = results_mu.into_inner() {
                                        for (m, res) in w2_results.drain(..) { w2_finalize_pre.insert(m, res); }
                                    }
                                }
                                if let Ok(shared) = memo_arc.lock() {
                                    shared_exp_memo.extend(shared.iter().map(|(k, v)| (k.clone(), v.clone())));
                                }
                            }
                        }
                    }
                    for (mod_name, (mod_audit_res, snap_auth_opt)) in w2_batch {
                        let Some(origin) = pending_audit_meta.remove(&mod_name) else {
                            continue;
                        };
                        let census_finalize_t = Instant::now();
                        let node = dag.nodes.get(&mod_name).expect("audited module in dag");
                        let preserve_lake =
                            preserve_project || package_is_read_only(&canon_dir, &node.pkg_root);
                        // W1.5-WARM-C: a fast-local `LocalOnly` module publishes its
                        // `local_unaudited` action under its wrapped key (gates below); every
                        // other excluded class stays outside the publication gate.
                        let local_write_mask = local_reuse.then(|| local_reuse_mask(&cache_eligibility, &mod_name)).flatten();
                        let local_write = local_write_mask.is_some();
                        let auth_dig_opt = match snap_auth_opt.as_ref() {
                            Some(ModuleAuditAuthority::Snapshot((snap, _, _))) => {
                                crate::zygote::ensure_bound_audit_closure(
                                    snap,
                                    "sched_finalize_verify",
                                )
                                .ok()
                                .and_then(|_| {
                                    crate::zygote::snapshot_module_artifact_set_digest(
                                        snap, &mod_name,
                                    )
                                })
                            }
                            Some(ModuleAuditAuthority::FastStore(fast_auth)) => replay_batch
                                .verify_fast_store_authority(fast_auth)
                                .then(|| fast_auth.artifact_digest.clone()),
                            Some(ModuleAuditAuthority::FastLocalUnaudited(dig))
                                if !kernel_audit =>
                            {
                                Some(dig.clone())
                            }
                            Some(ModuleAuditAuthority::FastLocalUnaudited(_)) | None => None,
                        };
                        let snap_matches_dig = |expected_dig: &str| -> bool {
                            auth_dig_opt.as_deref() == Some(expected_dig)
                        };

                        // W1.5-WARM-C: the pre-compile wrapped pair carried out of
                        // `PendingAuditOrigin::Compiled` (arm pattern bindings do not escape the
                        // arm closure, so it is forwarded here for the write-time race check).
                        let mut compiled_pre_pair: Option<(String, Option<String>)> = None;
                        let step_res: Result<AcceptedAuditStep> = match origin {
                            PendingAuditOrigin::CasRestored {
                                dig,
                                mod_key: cas_mod_key,
                                preserve_lake: cas_preserve,
                                materialized_freshly,
                                allow_sidecar_shm,
                                trace_log,
                                csimp_obs: cas_csimp_obs,
                                csimp_posture_key,
                            } => (|| {
                                let t_cas_fin = profile_phases.then(Instant::now);
                                if let Err(audit_err) = mod_audit_res {
                                    census_cause(&mod_name, "artifact_mismatch"); census_update(&mod_name, serde_json::json!({"outcome": "failed"}));
                                    wipe_node_locked(node, cas_preserve)?;
                                    return Err(audit_err.context(format!(
                                            "In-kernel `.olean` audit rejected materialized CAS hit for module `{}`",
                                            mod_name
                                        )));
                                }
                                let verified_dep_posture =
                                    compute_dep_csimp_posture(node, &compiled_csimp_obs).0;
                                if verified_dep_posture != csimp_posture_key {
                                    // Graceful fail-closed fallback: an upstream ancestor gained or
                                    // revealed `@[csimp]` posture after this module was speculatively
                                    // restored from CAS (e.g. legacy CAS entry without
                                    // `thm:csimp_posture` or `WarmAdopted` upstream). Transitively
                                    // roll back this module AND any speculatively restored/queued
                                    // descendants (mirroring `WarmAdopted` rollback), recompute
                                    // `spec_in_degree`, and re-evaluate cleanly with the exact
                                    // verified posture instead of aborting the build.
                                    let mut inv_stack: Vec<String> = vec![mod_name.clone()];
                                    let mut seen_inv: HashSet<String> = HashSet::new();
                                    seen_inv.insert(mod_name.clone());
                                    let mut to_invalidate: Vec<String> = Vec::new();
                                    while let Some(cur) = inv_stack.pop() {
                                        if let Some(deps) = dependents.get(&cur) {
                                            for d in deps {
                                                if seen_inv.insert(d.clone()) {
                                                    to_invalidate.push(d.clone());
                                                    inv_stack.push(d.clone());
                                                }
                                            }
                                        }
                                    }
                                    wipe_node_locked(node, cas_preserve)?;
                                    shared_exp_memo.remove(&(mod_name.clone(), false));
                                    shared_exp_memo.remove(&(mod_name.clone(), true));
                                    replay_batch.invalidate_memo();
                                    *module_epoch.entry(mod_name.clone()).or_insert(0) += 1;
                                    active_inflight_leases.remove(&mod_name);
                                    compile_keys.remove(&mod_name);
                                    spec_unlocked.remove(&mod_name);
                                    warm_spec_tainted.remove(&mod_name);
                                    unverified_published_mods.remove(&mod_name);
                                    probe_olean_digests.remove(&mod_name);
                                    probe_tier_digests.remove(&mod_name);
                                    probe_csimp_obs.remove(&mod_name);
                                    pending_csimp_obs.remove(&mod_name);
                                    evaluated_mods.remove(&mod_name);
                                    parked_for_compile.remove(&mod_name);
                                    for d in &to_invalidate {
                                        *module_epoch.entry(d.clone()).or_insert(0) += 1;
                                        active_inflight_leases.remove(d);
                                        compile_keys.remove(d);
                                        probe_olean_digests.remove(d);
                                        probe_tier_digests.remove(d);
                                        probe_csimp_obs.remove(d);
                                        pending_csimp_obs.remove(d);
                                        spec_unlocked.remove(d);
                                        warm_spec_tainted.remove(d);
                                        evaluated_mods.remove(d);
                                        parked_for_compile.remove(d);
                                        audited_waiting_ancestors.remove(d);
                                        let had_unverified = unverified_published_mods.remove(d);
                                        if let Some(d_orig) = pending_audit_meta.remove(d) {
                                            let d_pres = match d_orig {
                                                PendingAuditOrigin::CasRestored {
                                                    preserve_lake: p,
                                                    ..
                                                } => p,
                                                _ => {
                                                    preserve_project
                                                        || dag.nodes.get(d).is_some_and(|dn| {
                                                            package_is_read_only(
                                                                &canon_dir,
                                                                &dn.pkg_root,
                                                            )
                                                        })
                                                }
                                            };
                                            if let Some(dn) = dag.nodes.get(d) {
                                                wipe_node_locked(dn, d_pres)?;
                                            }
                                            shared_exp_memo.remove(&(d.clone(), false));
                                            shared_exp_memo.remove(&(d.clone(), true));
                                        } else if had_unverified {
                                            let d_pres = preserve_project
                                                || dag.nodes.get(d).is_some_and(|dn| {
                                                    package_is_read_only(
                                                        &canon_dir,
                                                        &dn.pkg_root,
                                                    )
                                                });
                                            if let Some(dn) = dag.nodes.get(d) {
                                                wipe_node_locked(dn, d_pres)?;
                                            }
                                            shared_exp_memo.remove(&(d.clone(), false));
                                            shared_exp_memo.remove(&(d.clone(), true));
                                        }
                                    }
                                    let mut inv_set: HashSet<&str> =
                                        to_invalidate.iter().map(|s| s.as_str()).collect();
                                    inv_set.insert(mod_name.as_str());
                                    ready_compile_heap
                                        .retain(|(_, Reverse(m))| !inv_set.contains(m.as_str()));
                                    if !to_invalidate.is_empty() {
                                        ready_to_evaluate
                                            .retain(|m| !inv_set.contains(m.as_str()));
                                        pending_audit_queue
                                            .retain(|m| !inv_set.contains(m.as_str()));
                                        finalize_queue
                                            .retain(|(m, _)| !inv_set.contains(m.as_str()));
                                    }
                                    for (m_name, &vdeg) in &in_degree {
                                        if !completed_mods.contains(m_name) {
                                            let mut sdeg = vdeg;
                                            for sp in &spec_unlocked {
                                                if !completed_mods.contains(sp)
                                                    && dependents
                                                        .get(sp)
                                                        .is_some_and(|l| l.contains(m_name))
                                                {
                                                    sdeg = sdeg.saturating_sub(1);
                                                }
                                            }
                                            spec_in_degree.insert(m_name.clone(), sdeg);
                                        }
                                    }
                                    let deg0 = in_degree.get(&mod_name).copied().unwrap_or(0) == 0;
                                    let spec0_ready =
                                        spec_in_degree.get(&mod_name).copied().unwrap_or(1) == 0
                                            && node
                                                .direct_dag_deps
                                                .iter()
                                                .all(|imp| probe_tier_digests.contains_key(imp));
                                    if deg0 || spec0_ready {
                                        ready_to_evaluate.push_back(mod_name.clone());
                                    }
                                    return Ok(None);
                                }
                                if let Some(obs) = cas_csimp_obs {
                                    pending_csimp_obs.entry(mod_name.clone()).or_insert_with(|| {
                                        let raw: Vec<String> = obs
                                            .entries
                                            .iter()
                                            .map(|e| match &e.scope {
                                                Some(s) => format!(
                                                    "scoped:{s}:{}->{}:{}",
                                                    e.from, e.to, e.theorem
                                                ),
                                                None => format!(
                                                    "global:{}->{}:{}",
                                                    e.from, e.to, e.theorem
                                                ),
                                            })
                                            .collect();
                                        (obs, raw)
                                    });
                                }
                                // W2-PARALLEL-RESTORE: always revalidate the live post-audit digest
                                // serially after the wave releases its flock (fast memoized stat
                                // check when unchanged; catches concurrent mutation and runs
                                // `wipe_node_locked` below). Only sidecar emission is elided when
                                // the wave already wrote them for this exact digest.
                                let w2_pre = w2_finalize_pre.remove(&mod_name);
                                let post_audit_dig = compute_olean_artifact_set_digest_with_policy(
                                    &node.olean_path,
                                    cas_preserve,
                                )?;
                                if post_audit_dig != dig || !snap_matches_dig(&dig) {
                                    wipe_node_locked(node, cas_preserve)?;
                                    anyhow::bail!(
                                            "Artifact digest mutated during `.olean` kernel audit for `{}`",
                                            mod_name
                                        );
                                }
                                if !json_output {
                                    print_lake_trace_log(&trace_log);
                                }
                                // `Some(Ok(_))` = the wave emitted the sidecars itself under its
                                // held `PUBLISH_LOCK` + exclusive package flock (admission
                                // required every publication gate). Anything else re-emits
                                // inline. Verified dep sources are recorded serially regardless
                                // of who wrote the sidecars.
                                let w2_wave_emitted = w2_pre.is_some_and(|r| r.is_ok_and(|post| post == dig));
                                let any_dep_mutated = node
                                    .direct_dag_deps
                                    .iter()
                                    .any(|d| mutated_mods.contains(d));
                                let setup_path = module_setup_json_path(node);
                                let sidecars_already_clean = !materialized_freshly
                                    && !cas_preserve
                                    && emit_lake_sidecars
                                    && allow_sidecar_shm
                                    && !any_dep_mutated
                                    && !waived_test_closure(&dag, node)
                                    && is_module_sidecars_clean_cached(
                                        node,
                                        &setup_path,
                                        &cas_mod_key,
                                        &dig,
                                        true,
                                    );
                                if !cas_preserve {
                                    sync_slean_untrusted_marker_locked(node, slean_backend_active && !kernel_audit)?;
                                }
                                if !cas_preserve && emit_lake_sidecars && !w2_wave_emitted && !sidecars_already_clean {
                                    write_lake_module_hashes_and_trace_with_memo(
                                        &cfg,
                                        &dag,
                                        node,
                                        &dig,
                                        Some(&post_audit_dig),
                                        true,
                                        &trace_log,
                                        &mut shared_exp_memo,
                                    )?;
                                    write_ephemeral_sidecar_atomic(
                                        &setup_path,
                                        &serde_json::to_vec(&build_setup_json(
                                            &cfg, &dag, node, None, None,
                                        )?)?,
                                    )?;
                                    if allow_sidecar_shm && !waived_test_closure(&dag, node) {
                                        store_module_sidecars_clean_cached(
                                            node,
                                            &setup_path,
                                            &cas_mod_key,
                                            &dig,
                                            true,
                                        );
                                    }
                                    prof_sidecar_emit += 1;
                                } else if !cas_preserve && emit_lake_sidecars {
                                    if w2_wave_emitted && allow_sidecar_shm && !waived_test_closure(&dag, node) {
                                        store_module_sidecars_clean_cached(
                                            node,
                                            &setup_path,
                                            &cas_mod_key,
                                            &dig,
                                            true,
                                        );
                                        prof_sidecar_emit += 1;
                                    } else if sidecars_already_clean {
                                        prof_sidecar_skip += 1;
                                    }
                                }
                                if materialized_freshly || any_dep_mutated {
                                    mutated_mods.insert(mod_name.clone());
                                }
                                if let Some(t) = t_cas_fin {
                                    prof_cas_finalize_us += t.elapsed().as_micros();
                                }
                                if kernel_audit && !is_untrusted && !cas_preserve && emit_lake_sidecars {
                                    record_verified_dep_source_cached(
                                        &cfg,
                                        &dag,
                                        node,
                                        cache_excluded_mods.contains(&mod_name),
                                        &dig,
                                        node.is_root_pkg,
                                        &olean_digests,
                                        &tier_digests,
                                        &mut verified_manifest_cache,
                                        true,
                                        cached_ws_inputs_digest.as_deref(),
                                    );
                                }
                                report.modules_cached += 1;
                                hb_cached.fetch_add(1, Ordering::Relaxed);
                                report.cached_modules.push(mod_name.clone());
                                census_update(&mod_name, serde_json::json!({
                                    "outcome": "cas", "published": false, "publish_reason": "reused",
                                    "finalize_us": census_finalize_t.elapsed().as_micros() as u64 }));
                                Ok(Some((dig, None)))
                            })(),
                            PendingAuditOrigin::WarmAdopted { dig, mod_key } => (|| {
                                let post_audit_dig =
                                    if mod_audit_res.is_ok() && snap_matches_dig(&dig) {
                                        compute_olean_artifact_set_digest_with_policy(
                                            &node.olean_path,
                                            preserve_lake,
                                        )
                                        .ok()
                                    } else {
                                        None
                                    };
                                if post_audit_dig.as_deref() != Some(dig.as_str()) {
                                    if adopt_only_enabled() {
                                        anyhow::bail!("replay-only ingest (`--no-compile`) rejected `{}` during kernel replay / KernelGate audit", mod_name);
                                    }
                                    if spec_unlocked.remove(&mod_name) {
                                        let mut inv_stack: Vec<String> = vec![mod_name.clone()];
                                        let mut seen_inv: HashSet<String> = HashSet::new();
                                        seen_inv.insert(mod_name.clone());
                                        let mut to_invalidate: Vec<String> = Vec::new();
                                        while let Some(cur) = inv_stack.pop() {
                                            if let Some(deps) = dependents.get(&cur) {
                                                for d in deps {
                                                    if seen_inv.insert(d.clone()) {
                                                        to_invalidate.push(d.clone());
                                                        inv_stack.push(d.clone());
                                                    }
                                                }
                                            }
                                        }
                                        *module_epoch.entry(mod_name.clone()).or_insert(0) += 1;
                                    active_inflight_leases.remove(&mod_name);
                                        compile_keys.remove(&mod_name);
                                        probe_olean_digests.remove(&mod_name);
                                        probe_tier_digests.remove(&mod_name);
                                        probe_csimp_obs.remove(&mod_name);
                                        pending_csimp_obs.remove(&mod_name);
                                        // Keep `mod_name` tainted across fallback recompilation until
                                        // its rebuilt `.olean` passes in-kernel audit (`module_accepted`).
                                        warm_spec_tainted.insert(mod_name.clone());
                                        for d in &to_invalidate {
                                            *module_epoch.entry(d.clone()).or_insert(0) += 1;
                                        active_inflight_leases.remove(d);
                                            compile_keys.remove(d);
                                            probe_olean_digests.remove(d);
                                            probe_tier_digests.remove(d);
                                            probe_csimp_obs.remove(d);
                                            pending_csimp_obs.remove(d);
                                            spec_unlocked.remove(d);
                                            warm_spec_tainted.remove(d);
                                            evaluated_mods.remove(d);
                                            parked_for_compile.remove(d);
                                            audited_waiting_ancestors.remove(d);
                                            let had_unverified =
                                                unverified_published_mods.remove(d);
                                            if let Some(d_orig) = pending_audit_meta.remove(d) {
                                                let d_pres = match d_orig {
                                                    PendingAuditOrigin::CasRestored {
                                                        preserve_lake: p,
                                                        ..
                                                    } => p,
                                                    _ => {
                                                        preserve_project
                                                            || dag.nodes.get(d).is_some_and(|dn| {
                                                                package_is_read_only(
                                                                    &canon_dir,
                                                                    &dn.pkg_root,
                                                                )
                                                            })
                                                    }
                                                };
                                                if let Some(dn) = dag.nodes.get(d) {
                                                    wipe_node_locked(dn, d_pres)?;
                                                }
                                                shared_exp_memo.remove(&(d.clone(), false));
                                                shared_exp_memo.remove(&(d.clone(), true));
                                            } else if had_unverified {
                                                let d_pres = preserve_project
                                                    || dag.nodes.get(d).is_some_and(|dn| {
                                                        package_is_read_only(
                                                            &canon_dir,
                                                            &dn.pkg_root,
                                                        )
                                                    });
                                                if let Some(dn) = dag.nodes.get(d) {
                                                    wipe_node_locked(dn, d_pres)?;
                                                }
                                            }
                                        }
                                        let mut inv_set: HashSet<&str> =
                                            to_invalidate.iter().map(|s| s.as_str()).collect();
                                        inv_set.insert(mod_name.as_str());
                                        ready_compile_heap.retain(|(_, Reverse(m))| {
                                            !inv_set.contains(m.as_str())
                                        });
                                        if !to_invalidate.is_empty() {
                                            ready_to_evaluate
                                                .retain(|m| !inv_set.contains(m.as_str()));
                                            pending_audit_queue
                                                .retain(|m| !inv_set.contains(m.as_str()));
                                            finalize_queue
                                                .retain(|(m, _)| !inv_set.contains(m.as_str()));
                                        }
                                        for (m_name, &vdeg) in &in_degree {
                                            if !completed_mods.contains(m_name) {
                                                let mut sdeg = vdeg;
                                                for sp in &spec_unlocked {
                                                    if !completed_mods.contains(sp)
                                                        && dependents
                                                            .get(sp)
                                                            .is_some_and(|l| l.contains(m_name))
                                                    {
                                                        sdeg = sdeg.saturating_sub(1);
                                                    }
                                                }
                                                spec_in_degree.insert(m_name.clone(), sdeg);
                                            }
                                        }
                                    }
                                    record_scheduler_test_event(
                                        "warm_fallback_to_compile",
                                        std::slice::from_ref(&mod_name),
                                    );
                                    census_cause(&mod_name, "artifact_mismatch");
                                    wipe_node_locked(node, preserve_lake)?;
                                    shared_exp_memo.remove(&(mod_name.clone(), false));
                                    shared_exp_memo.remove(&(mod_name.clone(), true));
                                    replay_batch.invalidate_memo();
                                    let prio = priorities[&mod_name];
                                    compile_keys.insert(mod_name.clone(), mod_key);
                                    // Warm-adopted fallback re-queues never pass the lookup-time
                                    // LocalOnly collection (adoption requires `!node_has_elab_host_
                                    // effects`); clear any stale pre-compile pair so the write-time
                                    // race check below refuses rather than trusting an old key.
                                    pre_compile_local_pairs.insert(mod_name.clone(), None);
                                    ready_compile_heap.push((prio, Reverse(mod_name.clone())));
                                    return Ok(None);
                                }
                                if !preserve_lake && !node.needs_c {
                                    let c_hash_path =
                                        PathBuf::from(format!("{}.hash", node.c_path.display()));
                                    if fs::symlink_metadata(&node.c_path).is_ok()
                                        || fs::symlink_metadata(&c_hash_path).is_ok()
                                    {
                                        let lock = PUBLISH_LOCK.get_or_init(|| Mutex::new(()));
                                        let _guard = lock.lock().map_err(|_| {
                                            anyhow::anyhow!(
                                                "Module artifact publication mutex poisoned"
                                            )
                                        })?;
                                        let _flock_guard =
                                            acquire_publish_flock(&node.pkg_root, false)?;
                                        crate::db::remove_artifact(&node.pkg_root, &node.c_path)?;
                                        crate::db::remove_artifact(&node.pkg_root, &c_hash_path)?;
                                    }
                                }
                                let existing_log = read_existing_trace_log(node);
                                if !json_output {
                                    print_lake_trace_log(&existing_log);
                                }
                                if !preserve_lake {
                                    sync_slean_untrusted_marker_locked(node, slean_backend_active && !kernel_audit)?;
                                }
                                if emit_lake_sidecars && !preserve_lake {
                                    write_lake_module_hashes_and_trace_with_memo(
                                        &cfg,
                                        &dag,
                                        node,
                                        &dig,
                                        Some(&dig),
                                        true,
                                        &existing_log,
                                        &mut shared_exp_memo,
                                    )?;
                                    if kernel_audit && !is_untrusted {
                                        record_verified_dep_source_cached(
                                            &cfg,
                                            &dag,
                                            node,
                                            cache_excluded_mods.contains(&mod_name),
                                            &dig,
                                            node.is_root_pkg,
                                            &olean_digests,
                                            &tier_digests,
                                            &mut verified_manifest_cache,
                                            true,
                                            cached_ws_inputs_digest.as_deref(),
                                        );
                                    }
                                    let setup_path = module_setup_json_path(node);
                                    write_ephemeral_sidecar_atomic(
                                        &setup_path,
                                        &serde_json::to_vec(&build_setup_json(
                                            &cfg, &dag, node, None, None,
                                        )?)?,
                                    )?;
                                    if !is_untrusted && !waived_test_closure(&dag, node) {
                                        store_module_sidecars_clean_cached(
                                            node,
                                            &setup_path,
                                            &mod_key,
                                            &dig,
                                            true,
                                        );
                                    }
                                }
                                mutated_mods.insert(mod_name.clone());
                                report.modules_up_to_date_reused += 1;
                                hb_cached.fetch_add(1, Ordering::Relaxed);
                                let warm_cas_store_opt = (!cache_excluded_mods.contains(&mod_name)
                                    && !node_cache_excluded_for_mode(&cfg, node, kernel_audit))
                                .then_some((mod_key, 0, existing_log));
                                census_update(&mod_name, serde_json::json!({
                                    "outcome": "up_to_date", "published": warm_cas_store_opt.is_some(),
                                    "publish_reason": if warm_cas_store_opt.is_some() { "cas_store" } else { "cache_excluded" },
                                    "finalize_us": census_finalize_t.elapsed().as_micros() as u64 }));
                                Ok(Some((dig, warm_cas_store_opt)))
                            })(
                            ),
                            PendingAuditOrigin::Compiled {
                                dig,
                                mod_key,
                                dur_ms,
                                stdout_str,
                                local_pair: pre_compile_pair,
                            } => (|| {
                                compiled_pre_pair = pre_compile_pair;
                                // `[hygiene] test_modules`: a module whose `run_cmd` was waived is
                                // tainted (never cached or published), so its test fixtures
                                // (probe axioms, inline externs) need not pass the publication
                                // gate; Lean's kernel still checked every declaration it added.
                                // Decided from the frozen classification: tainted when the DAG was
                                // built, and still the analysed bytes the DAG keyed.
                                let waived_test_module = cache_excluded_mods.contains(&mod_name)
                                    && (crate::splitter::hygiene_test_module(&mod_name)
                                        || crate::splitter::hygiene_negative_control_module(&mod_name))
                                    && load_source_analysis_cached(&node.src_path).is_ok_and(|an| {
                                        blake3::Hash::from(an.blake3).to_hex().as_str()
                                            == node.src_blake3.as_str()
                                            && (an.hygiene.waived_as_test_module(&mod_name)
                                                || an.hygiene.waived_as_negative_control_module(&mod_name))
                                    });
                                // Only publication-gate verdicts are waived; timeouts, replay and
                                // infrastructure failures still fail the build.
                                let mut audit_exempt = false;
                                if let Err(audit_err) = mod_audit_res {
                                    let verdict = format!("{audit_err:#}");
                                    if !(waived_test_module
                                        && verdict.contains("[TurboLean.KernelGate]"))
                                    {
                                        wipe_node_locked(node, preserve_lake)?;
                                        return Err(audit_err);
                                    }
                                    audit_exempt = true;
                                    eprintln!(
                                        "[turbo-lean] test module `{mod_name}` is outside the publication gate (built, never cached): {verdict}"
                                    );
                                    report.modules_outside_publication_gate.push(mod_name.clone());
                                    census_cause(&mod_name, "test_or_waiver");
                                }
                                let post_audit_dig = compute_olean_artifact_set_digest_with_policy(
                                    &node.olean_path,
                                    preserve_lake,
                                )?;
                                if post_audit_dig != dig || (!audit_exempt && !snap_matches_dig(&dig)) {
                                    wipe_node_locked(node, preserve_lake)?;
                                    anyhow::bail!(
                                            "Artifact digest mutated during `.olean` kernel audit for `{}`",
                                            mod_name
                                        );
                                }
                                let trace_log =
                                    parse_lean_diagnostics_for_lake(&cfg, node, &stdout_str);
                                if !json_output {
                                    print_lake_trace_log(&trace_log);
                                }
                                if !preserve_lake {
                                    sync_slean_untrusted_marker_locked(
                                        node,
                                        slean_backend_active && (!kernel_audit || audit_exempt),
                                    )?;
                                }
                                if emit_lake_sidecars && !preserve_lake {
                                    write_lake_module_hashes_and_trace_with_memo(
                                        &cfg,
                                        &dag,
                                        node,
                                        &dig,
                                        Some(&post_audit_dig),
                                        true,
                                        &trace_log,
                                        &mut shared_exp_memo,
                                    )?;
                                    if kernel_audit && !is_untrusted {
                                        record_verified_dep_source_cached(
                                            &cfg,
                                            &dag,
                                            node,
                                            cache_excluded_mods.contains(&mod_name),
                                            &dig,
                                            node.is_root_pkg,
                                            &olean_digests,
                                            &tier_digests,
                                            &mut verified_manifest_cache,
                                            true,
                                            cached_ws_inputs_digest.as_deref(),
                                        );
                                    }
                                    if !is_untrusted
                                        && (!slean_backend_active || kernel_audit)
                                        && !local_write
                                        && !audit_exempt
                                        && !waived_test_closure(&dag, node)
                                    {
                                        store_module_sidecars_clean_cached(
                                            node,
                                            &module_setup_json_path(node),
                                            &mod_key,
                                            &dig,
                                            true,
                                        );
                                    }
                                }
                                mutated_mods.insert(mod_name.clone());
                                report.modules_compiled += 1;
                                hb_compiled.fetch_add(1, Ordering::Relaxed);
                                report.compiled_modules.push(mod_name.clone());
                                let cas_store_opt = (!audit_exempt
                                    && (local_write
                                        || (!cache_excluded_mods.contains(&mod_name)
                                            && !node_cache_excluded_for_mode(&cfg, node, kernel_audit))))
                                .then_some((mod_key, dur_ms, trace_log));
                                census_update(&mod_name, serde_json::json!({
                                    "outcome": "compiled", "published": cas_store_opt.is_some(),
                                    "publish_reason": if audit_exempt { "outside_publication_gate" }
                                        else if cas_store_opt.is_some() { "cas_store" } else { "cache_excluded" },
                                    "finalize_us": census_finalize_t.elapsed().as_micros() as u64 }));
                                Ok(Some((dig, cas_store_opt)))
                            })(),
                        };

                        match step_res {
                            Ok(Some((accepted_dig, cas_req_opt))) => {
                                if kernel_audit
                                    && !is_untrusted
                                    && !crate::splitter::hygiene_negative_control_module(&mod_name)
                                {
                                    if let Some(ModuleAuditAuthority::Snapshot((
                                        ref snap,
                                        record_rep,
                                        record_aud,
                                    ))) = snap_auth_opt
                                    {
                                        if record_rep || record_aud {
                                            let ptr = std::sync::Arc::as_ptr(snap) as usize;
                                            let entry_idx = pending_snap_records
                                                .iter()
                                                .position(|(p, _, _, _)| *p == ptr)
                                                .unwrap_or_else(|| {
                                                    let idx = pending_snap_records.len();
                                                    pending_snap_records.push((
                                                        ptr,
                                                        std::sync::Arc::clone(snap),
                                                        Vec::new(),
                                                        Vec::new(),
                                                    ));
                                                    idx
                                                });
                                            if record_rep {
                                                pending_snap_records[entry_idx]
                                                    .2
                                                    .push(mod_name.clone());
                                            }
                                            if record_aud {
                                                pending_snap_records[entry_idx]
                                                    .3
                                                    .push(mod_name.clone());
                                            }
                                        }
                                    }
                                }
                                let mod_csimp_obs_pair = pending_csimp_obs.remove(&mod_name);
                                if let Some((ref obs, ref raw_entries)) = mod_csimp_obs_pair {
                                    compiled_csimp_obs.insert(mod_name.clone(), obs.clone());
                                    probe_csimp_obs.insert(mod_name.clone(), obs.clone());
                                    compiled_csimp_raw.insert(
                                        mod_name.clone(),
                                        (obs.imports.clone(), raw_entries.clone()),
                                    );
                                    if kernel_audit && !is_untrusted {
                                        // W1.5-CSIMP-B (fail-closed): in audited modes the compiled
                                        // `@[csimp]` posture observation must be persisted before the
                                        // module stands admitted — a failed store is a build error,
                                        // never a silent downgrade to unobserved/local posture.
                                        crate::zygote::store_compiled_module_csimp_observation(store, &cfg.toolchain, &accepted_dig, &obs.imports, raw_entries, trust_domain)
                                            .map_err(|e| anyhow::anyhow!("[TurboLean.KernelGate] failed to persist compiled `@[csimp]` posture observation for `{mod_name}`: {e:#}: fail-closed"))?;
                                    }
                                }
                                let mut precomputed_tiers: Option<ModuleArtifactTierDigests> = None;
                                if let Some((mut cas_key, cas_dur_ms, cas_trace_log)) = cas_req_opt {
                                    // Ensure CAS key reflects verified transitive ancestor `@[csimp]`
                                    // posture even when `mod_name` was compiled speculatively before
                                    // an ancestor carrying `@[csimp]` finished auditing.
                                    let (verified_dep_csimp, verified_posture_observed) =
                                        compute_dep_csimp_posture(node, &compiled_csimp_obs);
                                    if verified_dep_csimp.is_some() {
                                        match gather_module_dep_digests_and_dynlibs(
                                            &cfg,
                                            &dag,
                                            node,
                                            &tier_digests,
                                        )
                                        .and_then(|(dep_digs, _, dyn_digs)| {
                                            compute_module_cas_key_with_dynlibs_and_csimp(
                                                &cfg,
                                                node,
                                                &dep_digs,
                                                node.needs_c,
                                                &dyn_digs,
                                                verified_dep_csimp.as_deref(),
                                            )
                                        }) {
                                            Ok(recomputed_key) => cas_key = recomputed_key,
                                            Err(e) => {
                                                fatal_err = Some(e);
                                                break;
                                            }
                                        }
                                    }
                                    // W1.5-WARM-C: a `LocalOnly` module publishes only under a
                                    // freshly re-collected `local-policy-v1` identity bound to the
                                    // verified dep posture and current dep bytes; a collection
                                    // refusal forecloses publication — never the raw v8 key — and
                                    // publication additionally requires the complete expected
                                    // artifact set (the compiled C-ABI gate) on disk.
                                    let cas_write_key: Option<String> = if local_write {
                                        if !validate_materialized_module_artifacts(node, preserve_lake) {
                                            fatal_err = Some(anyhow::anyhow!(
                                                "LocalOnly module `{}` finished with an incomplete artifact set; refusing local publication",
                                                mod_name
                                            ));
                                            break;
                                        }
                                        // Write-time race check: the identity re-collected from the
                                        // current inputs must wrap to exactly the pre-compile wrapped
                                        // key. If anything the identity bound mutated while this
                                        // module compiled, the staged artifacts are stale for the new
                                        // key — refuse the write (the module completes without a CAS
                                        // entry and recompiles next build); never publish stale
                                        // artifacts under the new key.
                                        let recollected = {
                                            let _bypass_memo = LocalPolicyHashMemoBypassGuard::enter();
                                            gather_module_dep_digests_and_dynlibs(&cfg, &dag, node, &tier_digests).ok().and_then(|(dep_digs, _, _)| {
                                                try_collect_local_policy_identity(&cfg, &dag, node, trust_domain, local_write_mask.unwrap_or(0), &lean_path_env, &ld_library_path_env, &dep_digs, verified_dep_csimp.as_deref(), verified_posture_observed)
                                                    .map(|id| wrap_local_policy_key_pair(&id, &cas_key, None))
                                            })
                                        };
                                        match (compiled_pre_pair.as_ref(), recollected) {
                                            (Some((pre_wrapped, _)), Some((wrapped, _))) if wrapped == *pre_wrapped => Some(wrapped),
                                            _ => None,
                                        }
                                    } else {
                                        Some(cas_key)
                                    };
                                    match read_consistent_module_cas_blobs_locked(&canon_dir, node)
                                    {
                                        Ok(mut raw_items) => {
                                            // Compute tier digests directly from the already-read
                                            // staged bytes (eliminating redundant disk re-reads and
                                            // pre-populating BLAKE3 hashes for `CasHashJob`).
                                            match compute_module_artifact_tier_digests_from_staged_blobs(
                                                &node.olean_path,
                                                &mut raw_items,
                                            ) {
                                                Some(td) if td.full == accepted_dig => {
                                                    precomputed_tiers = Some(td);
                                                }
                                                Some(_) => {
                                                    fatal_err = Some(anyhow::anyhow!(
                                                        "Artifact tier digest mismatch after audit for `{}`",
                                                        mod_name
                                                    ));
                                                    break;
                                                }
                                                None => {
                                                    fatal_err = Some(anyhow::anyhow!(
                                                        "Missing `.olean` in staged CAS blobs after audit for `{}`",
                                                        mod_name
                                                    ));
                                                    break;
                                                }
                                            }
                                            if !cas_trace_log.is_empty() {
                                                match serde_json::to_vec(&cas_trace_log) {
                                                    Ok(log_bytes) => {
                                                        let sz = log_bytes.len() as u64;
                                                        let h = blake3::hash(&log_bytes)
                                                            .to_hex()
                                                            .to_string();
                                                        raw_items.push((
                                                            h,
                                                            log_bytes,
                                                            "trace_log".to_string(),
                                                            "thm:trace_log".to_string(),
                                                            sz,
                                                        ));
                                                    }
                                                    Err(e) => {
                                                        fatal_err = Some(e.into());
                                                        break;
                                                    }
                                                }
                                            }
                                            if let Some((ref imps, ref raw_csimp)) =
                                                compiled_csimp_raw.get(&mod_name)
                                            {
                                                match crate::kernel::serialize_compiled_csimp_observation_json(
                                                    imps,
                                                    raw_csimp,
                                                ) {
                                                    Ok(csimp_bytes) => {
                                                        let sz = csimp_bytes.len() as u64;
                                                        let h = blake3::hash(&csimp_bytes)
                                                            .to_hex()
                                                            .to_string();
                                                        raw_items.push((
                                                            h,
                                                            csimp_bytes,
                                                            "csimp_posture".to_string(),
                                                            "thm:csimp_posture".to_string(),
                                                            sz,
                                                        ));
                                                    }
                                                    Err(e) => {
                                                        fatal_err = Some(e);
                                                        break;
                                                    }
                                                }
                                            }
                                            // `None` (LocalOnly identity refused at write time)
                                            // skips publication: the module completes without a
                                            // CAS entry and simply recompiles next build.
                                            if let Some(cas_write_key) = cas_write_key {
                                                // W1.5-WARM-C: bind the complete output set —
                                                // (module, wrapped key, kind, path, size, content
                                                // hash) per row — into the `thm:local_manifest`
                                                // sidecar consumed by the restore-side output-set
                                                // validation.
                                                if local_write {
                                                    let man_rows: Vec<LocalOnlyManifestRow> = raw_items.iter().map(|(h, b, k, rp, sz)| (k.clone(), rp.clone(), *sz, if h.is_empty() { blake3::hash(b).to_hex().to_string() } else { h.clone() })).collect();
                                                    let set_digest = local_only_output_set_digest(&mod_name, &cas_write_key, &man_rows);
                                                    match serde_json::to_vec(&LocalOnlyOutputManifest { module: mod_name.clone(), key: cas_write_key.clone(), set_digest, rows: man_rows }) {
                                                        Ok(man_bytes) => {
                                                            let sz = man_bytes.len() as u64;
                                                            let h = blake3::hash(&man_bytes).to_hex().to_string();
                                                            raw_items.push((h, man_bytes, "local_manifest".to_string(), "thm:local_manifest".to_string(), sz));
                                                        }
                                                        Err(e) => { fatal_err = Some(e.into()); break; }
                                                    }
                                                }
                                                if cas_tx.send(CasHashJob { mod_name: mod_name.clone(), mod_key: cas_write_key, dur_ms: cas_dur_ms, raw_items }).is_ok() {
                                                    in_flight_cas += 1;
                                                } else {
                                                    active_inflight_leases.remove(&mod_name);
                                                    fatal_err = Some(anyhow::anyhow!("Background CAS hashing worker terminated unexpectedly"));
                                                    break;
                                                }
                                            } else {
                                                // W1.5-WARM-C: the write was refused (identity drift
                                                // or collection refusal), so release any inflight
                                                // lease immediately and do not claim published.
                                                active_inflight_leases.remove(&mod_name);
                                                census_update(&mod_name, serde_json::json!({"outcome": "compiled", "published": false, "publish_reason": "local_identity_refused"}));
                                            }
                                        }
                                        Err(e) => {
                                            active_inflight_leases.remove(&mod_name);
                                            fatal_err = Some(e);
                                            break;
                                        }
                                    }
                                } else {
                                    active_inflight_leases.remove(&mod_name);
                                }
                                let accepted_tiers = if let Some(td) = precomputed_tiers {
                                    td
                                } else {
                                    match compute_module_artifact_tier_digests_with_policy(
                                        &node.olean_path,
                                        preserve_lake,
                                    ) {
                                        Ok(td) if td.full == accepted_dig => td,
                                        Ok(_) => {
                                            fatal_err = Some(anyhow::anyhow!(
                                                "Artifact tier digest mismatch after audit for `{}`",
                                                mod_name
                                            ));
                                            break;
                                        }
                                        Err(e) => {
                                            fatal_err = Some(e);
                                            break;
                                        }
                                    }
                                };
                                olean_digests.insert(mod_name.clone(), accepted_dig.clone());
                                probe_olean_digests.insert(mod_name.clone(), accepted_dig);
                                tier_digests.insert(mod_name.clone(), accepted_tiers.clone());
                                probe_tier_digests.insert(mod_name.clone(), accepted_tiers);
                                let was_spec = spec_unlocked.remove(&mod_name);
                                warm_spec_tainted.remove(&mod_name);
                                unverified_published_mods.remove(&mod_name);
                                completed_mods.insert(mod_name.clone());
                                record_scheduler_test_event(
                                    "module_accepted",
                                    std::slice::from_ref(&mod_name),
                                );
                                if !is_untrusted && emit_lake_sidecars {
                                    if let Err(e) = build_wave_native_artifacts(
                                        &cfg,
                                        &dag,
                                        &canon_dir,
                                        std::slice::from_ref(&mod_name),
                                        preserve_project,
                                        &completed_mods,
                                        &mut built_shared_libs,
                                    ) {
                                        fatal_err = Some(e);
                                        break;
                                    }
                                    record_scheduler_test_event(
                                        "native_artifacts_ready",
                                        std::slice::from_ref(&mod_name),
                                    );
                                }
                                notify_module_accepted(&mod_name);
                                if let Some(deps) = dependents.get(&mod_name) {
                                    for dep_child in deps {
                                        if !was_spec {
                                            if let Some(sdeg) = spec_in_degree.get_mut(dep_child) {
                                                *sdeg = sdeg.saturating_sub(1);
                                            }
                                        }
                                        if let Some(deg) = in_degree.get_mut(dep_child) {
                                            *deg = deg.saturating_sub(1);
                                            if *deg == 0 {
                                                parked_for_compile.remove(dep_child);
                                                if let Some(wait_res) =
                                                    audited_waiting_ancestors.remove(dep_child)
                                                {
                                                    finalize_queue
                                                        .push_back((dep_child.clone(), wait_res));
                                                } else if !evaluated_mods.contains(dep_child)
                                                    && !ext_blocked_mods.contains(dep_child)
                                                {
                                                    ready_to_evaluate.push_back(dep_child.clone());
                                                }
                                            } else if spec_in_degree
                                                .get(dep_child)
                                                .copied()
                                                .unwrap_or(1)
                                                == 0
                                                && !evaluated_mods.contains(dep_child)
                                                && !parked_for_compile.contains(dep_child)
                                                && !ext_blocked_mods.contains(dep_child)
                                            {
                                                let child_ok =
                                                    dag.nodes.get(dep_child).is_some_and(|cn| {
                                                        compute_module_raw_import_dynlibs(&dag, cn)
                                                            .iter()
                                                            .all(|dp| dp.is_file())
                                                    });
                                                if child_ok {
                                                    ready_to_evaluate.push_back(dep_child.clone());
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                            Ok(None) => {}
                            Err(e) => {
                                fatal_err = Some(e);
                                break;
                            }
                        }
                    }
                    if fatal_err.is_some() {
                        break 'w2_fin;
                    }
                    }
                    if kernel_audit && fatal_err.is_none() && !pending_snap_records.is_empty() {
                        for (_, snap, rep_mods, aud_mods) in pending_snap_records {
                            if let Err(e) = crate::zygote::record_snapshot_modules_in_store(
                                store,
                                &cfg,
                                &snap,
                                &rep_mods,
                                &aud_mods,
                                &lean_path_env,
                                None,
                            ) {
                                fatal_err = Some(e);
                                break;
                            }
                        }
                        replay_batch.invalidate_memo();
                    }
                }
                SchedulerEvent::CasHashFinished {
                    mod_name,
                    mod_key,
                    dur_ms,
                    res,
                } => {
                    in_flight_cas = in_flight_cas.saturating_sub(1);
                    if fatal_err.is_some() {
                        continue;
                    }
                    match res {
                        Ok(hashed_items) => {
                            if batch_cas_commit_enabled {
                                pending_cas_bytes += hashed_items.iter().map(|i| i.1.len()).sum::<usize>();
                                let has_waiter = active_inflight_leases
                                    .get(&mod_name)
                                    .is_some_and(InflightModuleLease::has_waiter);
                                pending_cas_commits.push(PendingCasCommit { mod_name, mod_key, dur_ms, hashed_items });
                                if has_waiter || pending_cas_commits.len() >= W2_CAS_BATCH_MAX_MODULES || pending_cas_bytes >= W2_CAS_BATCH_MAX_BYTES {
                                    pending_cas_bytes = 0;
                                    let flushed: Vec<String> = pending_cas_commits.iter().map(|p| p.mod_name.clone()).collect();
                                    if let Err(e) = flush_pending(store, std::mem::take(&mut pending_cas_commits), &mut remote_manifest_cache) {
                                        fatal_err = Some(e);
                                        for m in flushed {
                                            active_inflight_leases.remove(&m);
                                        }
                                    } else {
                                        for m in flushed {
                                            if let Some(l) = active_inflight_leases.remove(&m) {
                                                l.mark_committed();
                                            }
                                        }
                                    }
                                }
                            } else if let Err(e) = commit_staged_module_cas_entry(
                                store,
                                &mod_key,
                                &cfg.toolchain,
                                trust_domain,
                                pin_level,
                                dur_ms,
                                hashed_items,
                            ) {
                                active_inflight_leases.remove(&mod_name);
                                fatal_err = Some(e);
                            } else {
                                if let Some(l) = active_inflight_leases.remove(&mod_name) {
                                    l.mark_committed();
                                }
                                if kernel_audit && !is_untrusted && trust_domain == "trusted" {
                                    if let Some(ref rem_url) = remote_cache_url {
                                        let replay_dig = dag.nodes.get(&mod_name).and_then(|n| {
                                            compute_replayed_olean_ilean_digest(&n.olean_path).ok()
                                        });
                                        let _ = crate::pack::try_push_remote_module_action(
                                        store,
                                        rem_url,
                                        remote_cache_token.as_deref(),
                                        &mut remote_manifest_cache,
                                        &mod_key,
                                        &mod_name,
                                        replay_dig.as_deref(),
                                        trust_domain,
                                        is_untrusted,
                                    );
                                    }
                                }
                            }
                        }
                        Err(e) => {
                            active_inflight_leases.remove(&mod_name);
                            fatal_err = Some(e);
                        }
                    }
                }
                SchedulerEvent::ExternalReplayFinished { res, elapsed_ms } => {
                    in_flight_ext_replay = false;
                    ext_replay_ms = elapsed_ms;
                    if fatal_err.is_some() {
                        continue;
                    }
                    match res {
                        Ok(ext_obs) => {
                            for (m, obs) in ext_obs {
                                compiled_csimp_obs.insert(m.clone(), obs.clone());
                                probe_csimp_obs.insert(m, obs);
                            }
                            replay_batch.invalidate_memo();
                            let unblocked: Vec<String> = ext_blocked_mods.drain().collect();
                            for mod_name in unblocked {
                                let deg0 = in_degree.get(&mod_name).copied().unwrap_or(1) == 0;
                                let sdeg0 =
                                    spec_in_degree.get(&mod_name).copied().unwrap_or(1) == 0;
                                if (deg0 || (sdeg0 && !parked_for_compile.contains(&mod_name)))
                                    && !evaluated_mods.contains(&mod_name)
                                {
                                    ready_to_evaluate.push_back(mod_name);
                                }
                            }
                        }
                        Err(e) => {
                            fatal_err = Some(e);
                        }
                    }
                }
            }
        }

        if profile_phases {
            eprintln!(
                "[turbo-lean][profile] sched_cas: lookup={}ms verify={}ms finalize={}ms sidecar_skip={} sidecar_emit={}",
                prof_cas_lookup_us / 1000,
                prof_cas_verify_us / 1000,
                prof_cas_finalize_us / 1000,
                prof_sidecar_skip,
                prof_sidecar_emit
            );
        }
        compile_shutdown.store(true, Ordering::SeqCst);
        compile_work_cv.notify_all();
        audit_shutdown.store(true, Ordering::SeqCst);
        audit_work_cv.notify_all();
        drop(result_tx);
        drop(cas_tx);

        // W2-C05-BATCH-CAS: flush the tail of the buffered CAS commits (never on a fatal error —
        // partial/failed state is dropped, never published) before any manifest flush or return.
        if fatal_err.is_none() && !pending_cas_commits.is_empty() {
            if let Err(e) = flush_pending(store, std::mem::take(&mut pending_cas_commits), &mut remote_manifest_cache) { fatal_err = Some(e); }
        }
        active_inflight_leases.clear();

        flush_all_verified_dep_manifests(&mut verified_manifest_cache);

        if let Some(err) = fatal_err {
            return Err(err);
        }
        if completed_mods.len() != dag.nodes.len() {
            anyhow::bail!(
                "Native module scheduler terminated before completing all DAG modules ({} of {} accepted)",
                completed_mods.len(),
                dag.nodes.len()
            );
        }
        Ok(())
    });
    drop(_heartbeat_guard);
    store.flush_deferred_action_hits(&mut deferred_cas_hits);

    let sched_ms = t_sched.elapsed().as_millis();
    if let Err(err) = scheduler_res {
        census_flush(&dag.topological_order);
        wipe_unverified_candidates(&pending_audit_meta, &unverified_published_mods)?;
        return Err(err);
    }
    let t_staged_paths = std::time::Instant::now();
    if !targets.is_empty() && emit_lake_sidecars {
        let mut staged = Vec::new();
        visit_module_outputs(&dag, &canon_dir, OutputPass::Stage, |_, path| {
            staged.push(path);
            Ok(())
        })?;
        report.staged_target_paths = staged;
    }

    let topo_rank: HashMap<&str, usize> = dag
        .topological_order
        .iter()
        .enumerate()
        .map(|(idx, m)| (m.as_str(), idx))
        .collect();
    report
        .compiled_modules
        .sort_by_key(|m| topo_rank.get(m.as_str()).copied().unwrap_or(usize::MAX));
    report
        .cached_modules
        .sort_by_key(|m| topo_rank.get(m.as_str()).copied().unwrap_or(usize::MAX));
    // W1.5-WARM-A census: flush one record per scheduled module in topological/name order.
    census_flush(&dag.topological_order);
    if !compiled_csimp_obs.is_empty() {
        let mut root_mods: Vec<String> = dag.nodes.keys().cloned().collect();
        root_mods.sort();
        root_mods.dedup();
        // Normalize `imports` to modules present in `compiled_csimp_obs` (excluding toolchain
        // builtins already bound by `lean_bin`) so `compute_workspace_transitive_csimp_posture_digest`
        // walks the exact non-sysroot compiled closure across DAG and external `.lake/packages/*`.
        let known_mods: HashSet<String> = compiled_csimp_obs.keys().cloned().collect();
        let closed_obs: BTreeMap<String, crate::kernel::CompiledModuleCsimpObservation> =
            compiled_csimp_obs
                .iter()
                .map(|(m, obs)| {
                    let imps = obs
                        .imports
                        .iter()
                        .filter(|i| known_mods.contains(*i))
                        .cloned()
                        .collect();
                    (
                        m.clone(),
                        crate::kernel::CompiledModuleCsimpObservation {
                            imports: imps,
                            entries: obs.entries.clone(),
                        },
                    )
                })
                .collect();
        let present_roots: Vec<String> = root_mods
            .into_iter()
            .filter(|r| closed_obs.contains_key(r))
            .collect();
        if !present_roots.is_empty() {
            report.transitive_csimp_posture_digest = Some(
                crate::kernel::compute_workspace_transitive_csimp_posture_digest(
                    &present_roots,
                    &closed_obs,
                )?,
            );
        }
    }
    validate_materialized_artifacts(&cfg)?;
    if !report.has_never_cache_modules && !kernel_audit && !is_untrusted {
        report.has_include_str_modules = dag.nodes.values().any(|node| node.uses_include_str);
        if !report.has_include_str_modules {
            let mut art_map: BTreeMap<PathBuf, bool> = BTreeMap::new();
            let mut add = |p: PathBuf, req: bool, with_hash: bool| {
                if with_hash {
                    art_map.entry(PathBuf::from(format!("{}.hash", p.display()))).and_modify(|r| *r |= req).or_insert(req);
                }
                art_map.entry(p).and_modify(|r| *r |= req).or_insert(req);
            };
            for node in dag.nodes.values() {
                add(node.olean_path.clone(), true, true);
                add(node.ilean_path.clone(), true, true);
                add(node.olean_path.with_extension("trace"), true, false);
                add(module_setup_json_path(node), false, false);
                add(PathBuf::from(format!("{}.server", node.olean_path.display())), node.is_module, true);
                add(PathBuf::from(format!("{}.private", node.olean_path.display())), node.is_module, true);
                add(node.olean_path.with_extension("ir"), node.is_module, true);
                add(node.olean_path.with_extension("ir.sig"), node.is_module, true);
                add(node.c_path.clone(), node.needs_c, true);
                for (_, ext_p) in &node.external_olean_deps {
                    add(ext_p.clone(), true, false);
                }
            }
            report.noop_artifact_paths = art_map.into_iter().collect();
        }
    }
    report.rbe_remote_hits = rbe_hits_counter.load(Ordering::Relaxed);
    report.rbe_local_fallbacks = rbe_fallbacks_counter.load(Ordering::Relaxed);
    if profile_phases {
        eprintln!(
            "[turbo-lean][profile] module_builder: cfg={}ms dag={}ms ext_digests={}ms ext_replay={}ms(n={}) scheduler={}ms staged_paths={}ms total={}ms (dag_nodes={} unique_ext={} compiled={} cached={})",
            cfg_ms,
            dag_ms,
            ext_digests_ms,
            ext_replay_ms,
            unverified_ext_count,
            sched_ms,
            t_staged_paths.elapsed().as_millis(),
            t_total.elapsed().as_millis(),
            dag.nodes.len(),
            olean_digests.len(),
            report.modules_compiled,
            report.modules_cached
        );
    }
    Ok(report)
}

pub(super) fn compute_cas_outputs_artifact_and_replay_digests(
    outputs: &[BlobEntry],
) -> Option<(ModuleArtifactTierDigests, String)> {
    let find_hash = |suffix: &str| -> Option<&str> {
        outputs
            .iter()
            .find(|e| {
                e.rel_path == suffix.trim_start_matches('/')
                    || e.rel_path.ends_with(suffix)
                    || e.rel_path.ends_with(&suffix.replace('/', "\\"))
            })
            .map(|e| e.blob_hash.as_str())
    };
    let olean_hex = find_hash(".olean")?;
    let srv_hex = find_hash(".olean.server");
    let priv_hex = find_hash(".olean.private");
    let ilean_hex = find_hash(".ilean");
    let ir_hex = find_hash(".ir");
    let ir_sig_hex = find_hash(".ir.sig");

    let fold_tier = |domain: &[u8], items: &[(&str, Option<&str>)]| -> Option<String> {
        let mut h = blake3::Hasher::new();
        h.update(domain);
        for &(tag, hex_opt) in items {
            let present = hex_opt.is_some();
            if tag != "olean" {
                h.update(&[u8::from(present)]);
            }
            if let Some(hex_str) = hex_opt {
                let raw_hash = crate::pack::decode_hex_fixed::<32>(hex_str).ok()?;
                update_lp(&mut h, tag.as_bytes(), &raw_hash);
            } else {
                update_lp(&mut h, tag.as_bytes(), b"");
            }
        }
        Some(h.finalize().to_hex().to_string())
    };

    let full = fold_tier(
        b"olean-art-v2\n",
        &[
            ("olean", Some(olean_hex)),
            ("srv", srv_hex),
            ("priv", priv_hex),
            ("ilean", ilean_hex),
            ("ir", ir_hex),
            ("ir_sig", ir_sig_hex),
        ],
    )?;
    let dep_export = fold_tier(
        b"olean-export-v2\n",
        &[
            ("olean", Some(olean_hex)),
            ("ir", ir_hex),
            ("ir_sig", ir_sig_hex),
        ],
    )?;
    let dep_meta = fold_tier(
        b"olean-meta-v1\n",
        &[
            ("olean", Some(olean_hex)),
            ("ir", ir_hex),
            ("ir_sig", ir_sig_hex),
        ],
    )?;

    let mut rep_h = blake3::Hasher::new();
    rep_h.update(b"turbo-lean-replayed-olean-ilean-v1\n");
    for (tag, hex_opt) in [
        ("olean", Some(olean_hex)),
        ("ilean", ilean_hex),
        ("srv", srv_hex),
        ("priv", priv_hex),
    ] {
        let present = hex_opt.is_some();
        rep_h.update(&[u8::from(present)]);
        if let Some(hex_str) = hex_opt {
            let raw_hash = crate::pack::decode_hex_fixed::<32>(hex_str).ok()?;
            update_lp(&mut rep_h, tag.as_bytes(), &raw_hash);
        } else {
            update_lp(&mut rep_h, tag.as_bytes(), b"");
        }
    }

    Some((
        ModuleArtifactTierDigests {
            full,
            dep_export,
            dep_meta,
        },
        rep_h.finalize().to_hex().to_string(),
    ))
}

pub fn build_cone_export_filter(
    store: &TurboStore,
    project_dir: &Path,
    cone_target: &str,
) -> Result<crate::pack::ExportInclusionFilter> {
    build_cone_export_filter_with(store, project_dir, &[cone_target.to_string()], true)
}

/// `build_cone_export_filter`; with `expand_deps = false` the cone is the trusted build's own
/// DAG, whose dependency packages are external `.olean`s: what `cache push` publishes when
/// dependency packages travel as dependency cones instead (a dependency with a Lake recipe, such
/// as ProofWidgets' `widgetJsAll`, cannot be expanded into nodes).
pub fn build_cone_export_filter_with(
    store: &TurboStore,
    project_dir: &Path,
    cone_targets: &[String],
    expand_deps: bool,
) -> Result<crate::pack::ExportInclusionFilter> {
    let targets: Vec<String> = cone_targets
        .iter()
        .map(|t| t.trim().to_string())
        .collect();
    anyhow::ensure!(
        !targets.is_empty() && targets.iter().all(|t| !t.is_empty()),
        "`--cone` target must be a non-empty module or library name"
    );
    let canon_dir = project_dir
        .canonicalize()
        .unwrap_or_else(|_| project_dir.to_path_buf());
    // Apply project `turbo-lean.toml` policy settings (only for env vars not already set by the
    // caller) so `--cone` CAS keys match those written by `turbo-lean build --project-dir`, and
    // restore them on exit.
    struct PolicyEnvRestore(Vec<(&'static str, Option<std::ffi::OsString>)>);
    impl Drop for PolicyEnvRestore {
        fn drop(&mut self) {
            for (k, prev) in self.0.drain(..) {
                match prev {
                    Some(v) => std::env::set_var(k, v),
                    None => std::env::remove_var(k),
                }
            }
        }
    }
    let mut _policy_guard = PolicyEnvRestore(Vec::new());
    if let Ok(Some(toml_txt)) = crate::splitter::read_project_config(&canon_dir, None) {
        let mut set_if_unset = |env_key: &'static str, val: Option<String>| {
            let prev = std::env::var_os(env_key);
            let is_unset_or_empty = prev
                .as_ref()
                .map(|v| v.to_string_lossy().trim().is_empty())
                .unwrap_or(true);
            if is_unset_or_empty {
                if let Some(v) = val.filter(|s| !s.trim().is_empty()) {
                    _policy_guard.0.push((env_key, prev));
                    std::env::set_var(env_key, v);
                }
            }
        };
        for (sec, field, env_key) in [
            ("axioms", "allow", crate::splitter::ALLOWED_AXIOMS_ENV),
            ("csimp", "allow", "TURBO_LEAN_ALLOWED_CSIMP"),
            ("unsafe", "allow", "TURBO_LEAN_ALLOWED_UNSAFE"),
            ("implemented_by", "allow", "TURBO_LEAN_ALLOWED_IMPLEMENTED_BY"),
            ("ffi", "allow", "TURBO_LEAN_ALLOWED_FFI"),
            ("ffi", "cache_sources", crate::splitter::FFI_CACHE_SOURCES_ENV),
            ("hygiene", "test_modules", crate::splitter::HYGIENE_TEST_MODULES_ENV),
            (
                "hygiene",
                "negative_control_modules",
                crate::splitter::HYGIENE_NEGATIVE_CONTROL_MODULES_ENV,
            ),
            ("host_effects", "trust", crate::splitter::TRUSTED_HOST_EFFECTS_ENV),
            (
                "host_effects",
                "trust_pure_elab",
                crate::splitter::TRUSTED_PURE_ELAB_ENV,
            ),
        ] {
            let joined = crate::shm_cache::toml_string_array(&toml_txt, sec, field)
                .map(|xs| xs.join(","));
            set_if_unset(env_key, joined);
        }
    }
    let cfg = resolve_project_config_with_trust(&canon_dir, false)?;
    // Expand dependency-package modules with fresh `.olean`s on disk as explicit `ModuleNode`s
    // in `dag.topological_order` (rather than pruned into `external_olean_deps`), so
    // `--cone <Target>` exports portable `module_unit` actions for a cold destination machine.
    let dag = if expand_deps {
        build_module_dag_for_cone_export(&cfg, &targets)?
    } else {
        build_module_dag_with_trust(&cfg, &targets, false)?
    };
    let preserve_project = crate::lake_build::worktree_auto_link_disabled(&canon_dir);

    let mut tier_digests: HashMap<String, ModuleArtifactTierDigests> = HashMap::new();
    let mut cone_csimp_obs: BTreeMap<String, crate::kernel::CompiledModuleCsimpObservation> =
        BTreeMap::new();
    let mut allowed_actions: HashSet<String> = HashSet::new();
    let mut allowed_replay_modules: HashSet<String> = HashSet::new();
    let mut allowed_replay_artifact_digests: HashSet<String> = HashSet::new();

    let (cone_lean_path_env, _) = build_lean_search_path(&cfg, false);
    let dump_fallback_csimp_obs =
        |target_mod: &str,
         target_olean: &Path,
         obs_map: &mut BTreeMap<String, crate::kernel::CompiledModuleCsimpObservation>| {
            if obs_map.contains_key(target_mod)
                || !target_olean.is_file()
                || !cfg.lean_bin.is_file()
            {
                return;
            }
            let req = vec![target_mod.to_string()];
            if let Ok(snap) =
                crate::zygote::materialize_bound_audit_closure(&cfg, &req, &cone_lean_path_env)
            {
                if let Ok((snap_lp, _)) =
                    crate::zygote::ensure_bound_audit_closure(&snap, "cone_export_csimp_dump")
                {
                    let pinned_fd = crate::zygote::snapshot_pinned_dir_raw_fd(&snap);
                    if let Ok(reply) = crate::zygote::dump_module_csimp_with_zygote(
                        &store.root,
                        &cfg,
                        &req,
                        &snap_lp,
                        &[],
                        false,
                        pinned_fd,
                    ) {
                        if let Ok(parsed) = crate::zygote::parse_dump_module_csimp_reply(&reply) {
                            for (m, (obs, _)) in parsed {
                                obs_map.entry(m).or_insert(obs);
                            }
                        }
                    }
                }
            }
        };

    for node in dag.nodes.values() {
        allowed_replay_modules.insert(node.module_name.clone());
        for (ext_mod, ext_path) in &node.external_olean_deps {
            allowed_replay_modules.insert(ext_mod.clone());
            if !tier_digests.contains_key(ext_mod) {
                let preserve_ext = preserve_project || !ext_path.starts_with(&canon_dir);
                if let Ok(td) =
                    compute_module_artifact_tier_digests_with_policy(ext_path, preserve_ext)
                {
                    let ck = crate::zygote::csimp_observation_cache_action_key(&td.full);
                    if let Ok(Some(outs)) = store.get_cached_action(&ck, "trusted") {
                        if let Ok(Some(obs)) =
                            crate::zygote::read_cached_csimp_posture_blob(store, &outs)
                        {
                            cone_csimp_obs.insert(ext_mod.clone(), obs);
                        }
                    }
                    dump_fallback_csimp_obs(ext_mod, ext_path, &mut cone_csimp_obs);
                    tier_digests.insert(ext_mod.clone(), td);
                }
                if let Ok(rd) = compute_replayed_olean_ilean_digest(ext_path) {
                    allowed_replay_artifact_digests.insert(rd);
                }
            }
        }
    }

    let tainted_elab_host_effect_mods = compute_tainted_elab_host_effect_modules(&cfg, &dag);
    for mod_name in &dag.topological_order {
        let Some(node) = dag.nodes.get(mod_name) else {
            continue;
        };
        let preserve_node =
            preserve_project || package_is_read_only(&canon_dir, &node.pkg_root);
        let Ok((dep_digests_vec, _, dynlib_digests)) =
            gather_module_dep_digests_and_dynlibs(&cfg, &dag, node, &tier_digests)
        else {
            if let Ok(disk_td) =
                compute_module_artifact_tier_digests_with_policy(&node.olean_path, preserve_node)
            {
                let ck = crate::zygote::csimp_observation_cache_action_key(&disk_td.full);
                if let Ok(Some(outs)) = store.get_cached_action(&ck, "trusted") {
                    if let Ok(Some(obs)) =
                        crate::zygote::read_cached_csimp_posture_blob(store, &outs)
                    {
                        cone_csimp_obs.insert(mod_name.clone(), obs);
                    }
                }
                dump_fallback_csimp_obs(mod_name, &node.olean_path, &mut cone_csimp_obs);
                tier_digests.insert(mod_name.clone(), disk_td);
            }
            if let Ok(rd) = compute_replayed_olean_ilean_digest(&node.olean_path) {
                allowed_replay_artifact_digests.insert(rd);
            }
            continue;
        };
        let dep_csimp_posture = compute_dep_csimp_posture_for_node(&dag, node, &cone_csimp_obs).0;
        let (key_no_c, key_with_c_opt) = compute_module_cas_key_pair_with_dynlibs_and_csimp(
            &cfg,
            node,
            &dep_digests_vec,
            false,
            true,
            &dynlib_digests,
            dep_csimp_posture.as_deref(),
        )?;
        let key_with_c = key_with_c_opt.expect("also_compute_needs_c_true=true");
        let mut resolved_tiers: Option<ModuleArtifactTierDigests> = None;
        if !tainted_elab_host_effect_mods.contains(mod_name) {
            for cand_key in [&key_no_c, &key_with_c] {
                if let Ok(Some(outputs)) = store.get_cached_action(cand_key, "trusted") {
                    allowed_actions.insert(cand_key.clone());
                    if let Ok(Some(obs)) =
                        crate::zygote::read_cached_csimp_posture_blob(store, &outputs)
                    {
                        cone_csimp_obs.insert(mod_name.clone(), obs);
                    }
                    if let Some((art_tiers, rep_dig)) =
                        compute_cas_outputs_artifact_and_replay_digests(&outputs)
                    {
                        let preferred_key = if node.needs_c { &key_with_c } else { &key_no_c };
                        if resolved_tiers.is_none() || cand_key == preferred_key {
                            resolved_tiers = Some(art_tiers);
                        }
                        allowed_replay_artifact_digests.insert(rep_dig);
                    }
                }
            }
        }
        // Populate `resolved_tiers` from on-disk artifacts BEFORE looking up `csimp_obs:<full>`
        // so prebuilt external `.lake/packages/*` modules expanded into `dag.nodes` (which have
        // `csimp_obs:<full>` in CAS but no `module_unit` action) resolve their `@[csimp]` posture
        // before downstream root modules compute `dep_csimp_posture`.
        if resolved_tiers.is_none() {
            if let Ok(disk_td) =
                compute_module_artifact_tier_digests_with_policy(&node.olean_path, preserve_node)
            {
                resolved_tiers = Some(disk_td);
            }
        }
        if !cone_csimp_obs.contains_key(mod_name) {
            if let Some(ref td) = resolved_tiers {
                let ck = crate::zygote::csimp_observation_cache_action_key(&td.full);
                if let Ok(Some(outs)) = store.get_cached_action(&ck, "trusted") {
                    if let Ok(Some(obs)) =
                        crate::zygote::read_cached_csimp_posture_blob(store, &outs)
                    {
                        cone_csimp_obs.insert(mod_name.clone(), obs);
                    }
                }
            }
            if !cone_csimp_obs.contains_key(mod_name) {
                dump_fallback_csimp_obs(mod_name, &node.olean_path, &mut cone_csimp_obs);
            }
        }
        if let Ok(rd) = compute_replayed_olean_ilean_digest(&node.olean_path) {
            allowed_replay_artifact_digests.insert(rd);
        }
        if let Some(td) = resolved_tiers {
            tier_digests.insert(mod_name.clone(), td);
        }
    }

    Ok(crate::pack::ExportInclusionFilter {
        allowed_actions: Some(allowed_actions),
        allowed_replay_modules: Some(allowed_replay_modules),
        allowed_replay_artifact_digests: Some(allowed_replay_artifact_digests),
    })
}

// ---- W1.5-WARM-A census flush: deterministic topological/name order, one JSON object per line.

/// Finalize accumulated records: sort `causes` by the locked precedence, pick `primary`, stamp
/// `elapsed_us` (ready→terminal), default unprocessed modules to `outcome: "blocked"`, order by
/// `topo` (then name), and capture whole-build aggregates for the run summary.
pub(crate) fn census_drain_ordered(topo: &[String]) -> Vec<crate::module_builder::CensusRecord> {
    if !census_enabled() { return Vec::new(); }
    let mut st = census_state();
    let mut stats: BTreeMap<String, (usize, Vec<u64>, u64)> = BTreeMap::new();
    let mut outcomes: BTreeMap<String, usize> = BTreeMap::new();
    let (mut ordered, mut work_us) = (Vec::new(), 0u64);
    for (name, mut rec) in std::mem::take(&mut st.records) {
        // Cause-only stubs (external dependencies outside the DAG): no invented module events.
        if !rec.contains_key("package") { continue; }
        let causes: Vec<String> = rec.get("causes").and_then(|c| c.as_array())
            .map(|a| a.iter().filter_map(|v| v.as_str().map(str::to_string)).collect()).unwrap_or_default();
        let mut sorted = causes.clone();
        sorted.sort_by_key(|c| CENSUS_PRECEDENCE.iter().position(|p| p == c).unwrap_or(usize::MAX));
        let primary = census_primary(&causes.iter().map(String::as_str).collect::<Vec<_>>()).to_string();
        rec.insert("causes".into(), serde_json::json!(sorted));
        rec.insert("primary".into(), serde_json::json!(primary));
        if let (Some(a), Some(b)) = (st.ready.get(&name).copied(), st.done.get(&name).copied()) {
            rec.insert("elapsed_us".into(), serde_json::json!(b.duration_since(a).as_micros() as u64));
        }
        if !rec.contains_key("outcome") { rec.insert("outcome".into(), serde_json::json!("blocked")); }
        let outcome = rec.get("outcome").and_then(|v| v.as_str()).map(str::to_string).unwrap_or_default();
        let compile_us = rec.get("compile_us").and_then(|v| v.as_u64()).unwrap_or(0);
        let elapsed_us = rec.get("elapsed_us").and_then(|v| v.as_u64()).unwrap_or(0);
        let e = stats.entry(primary).or_default(); e.0 += 1; e.1.push(elapsed_us); e.2 += compile_us;
        *outcomes.entry(outcome).or_default() += 1; work_us += compile_us;
        ordered.push((topo.iter().position(|t| t == &name).unwrap_or(usize::MAX), name, rec));
    }
    ordered.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
    let mp95 = |mut v: Vec<u64>| -> (u64, u64) {
        v.sort_unstable();
        (v.get(v.len() / 2).copied().unwrap_or(0), v.get(v.len().saturating_sub(1) * 95 / 100).copied().unwrap_or(0))
    };
    let mut summary = crate::module_builder::CensusRecord::new();
    summary.insert("modules_total".into(), serde_json::json!(ordered.len())); summary.insert("outcomes".into(), serde_json::json!(outcomes));
    summary.insert("compile_work_us".into(), serde_json::json!(work_us));
    summary.insert("by_primary".into(), serde_json::json!(stats.iter().map(|(k, (n, el, w))| (
        k.clone(), serde_json::json!({"count": n, "median_elapsed_us": mp95(el.clone()).0, "p95_elapsed_us": mp95(el.clone()).1, "compile_us": w})
    )).collect::<std::collections::BTreeMap<_, _>>()));
    st.summary = Some(summary);
    let drained: Vec<crate::module_builder::CensusRecord> = ordered.into_iter().map(|(_, _, r)| r).collect();
    st.last_flush = Some(drained.clone());
    drained
}

/// Snapshot of the records most recently finalized by `census_drain_ordered` (test/inspection hook;
/// empty while the census is disabled).
#[cfg(test)] pub(crate) fn census_last_flush() -> Vec<crate::module_builder::CensusRecord> {
    if census_enabled() { census_state().last_flush.clone().unwrap_or_default() } else { Vec::new() }
}

/// Emit one versioned JSON object per record on stderr (never stdout), topological order first.
pub(crate) fn census_flush(topo: &[String]) {
    for rec in census_drain_ordered(topo) { if let Ok(line) = serde_json::to_string(&rec) { eprintln!("{line}"); } }
}

/// Emit the whole-build summary line (build elapsed, link time, counts, summed compile work and
/// per-reason median/p95 separately). Consumes the aggregates captured by `census_drain_ordered`.
pub(crate) fn census_emit_summary(build_ms: u64, link_us: Option<u64>) {
    if !census_enabled() { return; }
    let mut st = census_state();
    let mut s = st.summary.take().unwrap_or_default();
    s.insert("v".into(), serde_json::json!(1)); s.insert("run".into(), serde_json::json!(st.run.clone()));
    s.insert("kind".into(), serde_json::json!("build_summary")); s.insert("whole_build_hit".into(), serde_json::json!(st.whole_build_hit));
    s.insert("build_ms".into(), serde_json::json!(build_ms));
    if let Some(link) = link_us { s.insert("link_us".into(), serde_json::json!(link)); }
    st.last_summary = Some(s.clone());
    if let Ok(line) = serde_json::to_string(&s) { eprintln!("{line}"); }
}

#[cfg(test)]
mod w2_rss_tests {
    use super::*;

    /// Pin the ambient env these tests depend on: they explicitly set the anon-budget
    /// percentage and the PSI veto threshold instead of trusting ambient values.
    fn w2_rss_test_env() { std::env::set_var("TURBO_LEAN_COMPILE_ANON_BUDGET_PCT", "50"); std::env::set_var("TURBO_LEAN_RSS_PSI_VETO_AVG10", "25"); }
    fn w2_rss_restore_env(k: &str, v: Option<std::ffi::OsString>) { match v { Some(v) => std::env::set_var(k, v), None => std::env::remove_var(k) } }

    #[test] fn w2_rss_calibrated_admission_8gib_vs_16gib() {
        w2_rss_test_env();
        // R-16 page-cache headroom: only half of the effective budget is reservable as private
        // anon; the rest stays page cache for the shared, mmapped `.olean` closure.
        assert_eq!(w2_rss_anon_budget_mb(8192), 4096);
        assert_eq!(w2_rss_anon_budget_mb(16_384), 8192);
        // Calibrated unknown-module estimate: the measured ~450-512 MiB median scaled modestly
        // by source/imports — never a fixed 4 GiB per-module assumption.
        let st = RssAdmissionState::new(0);
        let est = st.unknown_estimate_mb(200_000, 10);
        assert!((512..=1024).contains(&est), "calibrated estimate {est} MiB in the measured band");
        assert_eq!(st.module_estimate_mb(Some(3072), 0, 0), 3072, "historical receipt wins");
        let admit_all = |budget_mb: u64| {
            let (mut sim, mut n) = (RssAdmissionState::new(0), 0usize);
            while n < 16 {
                let next = sim.unknown_estimate_mb(200_000, 10);
                if !sim.admit(n, next, None, None, Some(budget_mb), None) { break; }
                sim.reserve(&format!("M{n}"), 0, next, false); n += 1;
            }
            n
        };
        let admitted8 = admit_all(w2_rss_anon_budget_mb(8192));
        let admitted16 = admit_all(w2_rss_anon_budget_mb(16_384));
        assert!(admitted8 > 2, "8 GiB cap admits >2 calibrated unknown workers, got {admitted8}");
        assert!(admitted16 > admitted8, "16 GiB admits strictly more than 8 GiB");
        // Heavy module with a 3 GiB historical peak: one fits under 8 GiB, two are capped
        // (6144 > 4096 MiB anon) to prevent OOM — while both fit a 16 GiB budget.
        let heavy = st.module_estimate_mb(Some(3072), 0, 0);
        assert!(st.admit(0, heavy, None, Some(90.0), Some(4096), None), "first job always admitted");
        let mut one_heavy = RssAdmissionState::new(0); one_heavy.reserve("Heavy", 0, heavy, true);
        assert!(!one_heavy.admit(1, heavy, None, None, Some(4096), None), "second 3 GiB worker must be capped under 8 GiB");
        assert!(one_heavy.admit(1, heavy, None, None, Some(8192), None), "two 3 GiB workers fit 16 GiB");
        // P1#4 (Astra fix 3): absolute remaining cgroup capacity vetoes a dispatch that fits the
        // reservation budget but not the live cgroup headroom (pre-existing pressure respected).
        let plain = RssAdmissionState::new(0);
        assert!(!plain.admit(1, 512, None, None, Some(4096), Some(511)));
        assert!(plain.admit(1, 512, None, None, Some(4096), Some(512)));
        // Live-signal guard: measured usage above the reservation ledger overrides it, so
        // estimates that turned out too low still defer dispatches before an OOM.
        let mut drifted = RssAdmissionState::new(1000); drifted.reserve("A", 0, 512, false);
        assert!(!drifted.admit(1, 512, Some(4600), None, Some(4096), None));
        assert!(drifted.admit(1, 512, Some(1500), None, Some(4096), None));
    }

    #[test] fn w2_rss_burst_dispatch_reservations_veto_cgroup_headroom() {
        w2_rss_test_env();
        // Astra fix 3: 600 MiB of cgroup headroom cannot hold a burst of 512 MiB dispatches all
        // issued before any worker allocated RSS — outstanding reservations count against it.
        let (mut sim, mut dispatched) = (RssAdmissionState::new(0), 0);
        for i in 0..4 {
            if sim.admit(i, 512, None, None, Some(4096), Some(600)) { sim.reserve(&format!("B{i}"), 0, 512, false); dispatched += 1; }
        }
        assert_eq!(dispatched, 1, "600 MiB holds exactly one 512 MiB burst dispatch, got {dispatched}");
        // Unrelated memory growth in `live_mb` (512 MiB above baseline) must NOT discount
        // outstanding reservations: 512 reserved + 512 candidate = 1024 > 600 remaining => veto.
        let mut part = RssAdmissionState::new(0); part.reserve("P", 0, 512, false);
        assert!(!part.admit(1, 512, Some(512), None, Some(4096), Some(600)), "unrelated 512 MiB growth must not waive 512 reserved + 512 est > 600 remaining");
        assert!(part.admit(1, 512, Some(512), None, Some(4096), Some(1024)), "1024 remaining covers 512 reserved + 512 candidate");
        assert!(part.admit(0, 512, Some(512), None, Some(4096), Some(600)), "zero active workers still admit for forward progress");
        // Finishing workers retire their reservation and re-open the window (no deadlock).
        assert_eq!(part.retire("P", 0), Some(false));
        assert!(part.admit(1, 512, None, None, Some(4096), Some(512)));
    }

    #[test] fn w2_rss_psi_veto_defers_but_never_deadlocks() {
        w2_rss_test_env();
        let st = RssAdmissionState::new(0);
        // Elevated PSI with an active worker defers further dispatches; sub-threshold or
        // unreadable PSI admits; zero active workers ALWAYS admit — never a deadlock.
        assert!(!st.admit(1, 512, None, Some(60.0), Some(4096), None) && st.admit(1, 512, None, Some(24.9), Some(4096), None) && st.admit(1, 512, None, None, Some(4096), None));
        assert!(st.admit(0, 512, None, Some(99.0), Some(0), None) && st.admit(0, 512, None, Some(99.0), None, None));
        // Simulation: PSI stuck high defers while a worker is active, but finishing workers
        // drain the active set to zero, at which point admission always resumes.
        let mut sim = RssAdmissionState::new(0); sim.reserve("A", 0, 512, false);
        let mut queue: std::collections::VecDeque<String> = ["B", "C", "D", "E"].iter().map(|s| s.to_string()).collect();
        let (mut active, mut tick) = (1usize, 0);
        while (!queue.is_empty() || active > 0) && tick < 64 {
            tick += 1;
            if let Some(m) = queue.front().cloned() {
                if sim.admit(active, 512, None, Some(90.0), Some(4096), None) { sim.reserve(&m, 0, 512, false); queue.pop_front(); active += 1; }
            }
            if active > 0 {
                active -= 1;
                if let Some((m, ep)) = sim.reserved.keys().next().cloned() { assert_eq!(sim.retire(&m, ep), Some(false), "reserved generation retires"); }
            }
        }
        assert!(queue.is_empty() && active == 0, "PSI veto defers, never deadlocks: queue={queue:?} active={active}");
    }

    #[test] fn w2_rss_online_calibration_updates_unknown_estimate() {
        w2_rss_test_env();
        let mut st = RssAdmissionState::new(0);
        assert_eq!(st.unknown_estimate_mb(0, 0), 512, "calibrated prior before measurements");
        // P2#2: only a successful, reserved, current-epoch completion reaches record_measured_peak.
        st.record_measured_peak(450, false); assert_eq!(st.unknown_estimate_mb(0, 0), 450);
        st.record_measured_peak(550, false); assert_eq!(st.unknown_estimate_mb(0, 0), 500, "running mean of measured peaks");
        // Historical-receipt modules never feed the unknown-class estimator.
        st.reserve("H", 0, 3000, true); assert_eq!(st.retire("H", 0), Some(true));
        st.record_measured_peak(4000, true); assert_eq!(st.unknown_estimate_mb(0, 0), 500);
        // Scaling stays modest, capped at 2x the calibrated base.
        assert_eq!(st.unknown_estimate_mb(64 * 1024 * 1024, 64), 1000);
        assert!(st.unknown_estimate_mb(u64::MAX, 64) <= 1000);
        // Retiring frees the reserved budget for the next dispatch.
        let mut sim = RssAdmissionState::new(0); sim.reserve("D", 0, 512, false);
        assert!(!sim.admit(1, 512, None, None, Some(512), None));
        assert!(sim.retire("D", 0).is_some(), "reservation released");
        assert!(sim.admit(1, 512, None, None, Some(512), None));
    }

    #[test] fn w2_rss_explicit_budget_intersects_cgroup_cap_both_directions() {
        w2_rss_test_env();
        // P1#1: the explicit budget and the cgroup cap intersect via min() — in BOTH directions:
        // a cgroup cap tighter than the explicit budget wins, and vice versa.
        assert_eq!(w2_rss_intersect_budgets(Some(16_384), Some(4_096)), Some(4_096), "cgroup cap wins when tighter"); assert_eq!(w2_rss_intersect_budgets(Some(2_048), Some(8_192)), Some(2_048), "explicit budget wins when tighter");
        assert_eq!(w2_rss_intersect_budgets(Some(2_048), None), Some(2_048), "explicit-only keeps the explicit budget"); assert_eq!(w2_rss_intersect_budgets(None, Some(8_192)), Some(8_192), "cgroup-only keeps the cgroup cap");
        assert_eq!(w2_rss_intersect_budgets(None, None), None, "no budgets -> unbounded (D1)"); assert_eq!(w2_rss_intersect_budgets(Some(8_192), None).map(w2_rss_anon_budget_mb), Some(4_096), "R-16 anon share applies AFTER the intersection");
    }

    #[test] fn w2_rss_stale_epoch_and_failed_completions_never_clobber_or_contaminate() {
        w2_rss_test_env();
        // P1#3: reservations are keyed (module, epoch); a stale-epoch completion can neither
        // release nor clobber the newer generation's reservation.
        let mut st = RssAdmissionState::new(0); st.reserve("M", 3, 512, false);
        assert_eq!(st.retire("M", 2), None, "stale-epoch completion matches nothing"); assert_eq!(st.committed_mb(None), 512, "epoch-3 reservation intact");
        assert!(!st.admit(1, 512, None, None, Some(512), None), "stale completion must not free budget");
        assert_eq!(st.retire("M", 3), Some(false), "current generation retires"); assert_eq!(st.retire("M", 3), None, "duplicate completion releases nothing");
        assert_eq!(st.committed_mb(None), 0); assert!(st.admit(1, 512, None, None, Some(512), None), "budget freed after the real retire");
        // P2#2: a FAILED compile releases its reservation but never feeds the online estimator
        // (record_measured_peak is only reached on success) — no contamination.
        let mut failed = RssAdmissionState::new(0); failed.reserve("F", 1, 512, false);
        assert!(failed.retire("F", 1).is_some(), "failed completion still releases the reservation");
        assert_eq!(failed.unknown_estimate_mb(0, 0), 512, "failed compile did not contaminate calibration"); assert_eq!(failed.committed_mb(None), 0, "failed completion freed its reservation");
    }

    #[test] fn w2_rss_stale_epoch_success_retires_without_contaminating_estimates() {
        w2_rss_test_env();
        // Astra fix 4: a rolled-back generation finishing successfully releases its reservation
        // but must NOT fold its peak into the online estimator nor persist a receipt.
        let mut st = RssAdmissionState::new(0); st.reserve("R", 1, 512, false);
        assert_eq!(st.complete_result("R", 1, false, true, Some(600 * 1024)), None, "stale-epoch success persists nothing");
        assert_eq!(st.unknown_estimate_mb(0, 0), 512, "estimator uncontaminated by the stale generation"); assert_eq!(st.committed_mb(None), 0, "stale reservation still released (no budget leak)");
        st.reserve("R", 2, 512, false); assert_eq!(st.complete_result("R", 2, true, true, Some(450 * 1024)), Some(450 * 1024), "current-epoch success records + persists");
        assert_eq!(st.unknown_estimate_mb(0, 0), 450, "current-epoch peak calibrated");
        // Failed (or fatal) completions persist nothing even in the current epoch.
        st.reserve("R", 3, 512, false); assert_eq!(st.complete_result("R", 3, true, false, Some(900 * 1024)), None, "failed completion persists nothing");
        assert_eq!(st.unknown_estimate_mb(0, 0), 450); assert_eq!(st.committed_mb(None), 0, "failed completion released its reservation");
        // Historical-receipt reservations persist their peak but never feed the estimator.
        st.reserve("H", 5, 3000, true); assert_eq!(st.complete_result("H", 5, true, true, Some(4000 * 1024)), Some(4000 * 1024), "historical peak persists");
        assert_eq!(st.unknown_estimate_mb(0, 0), 450, "historical-class peak never feeds the unknown estimator");
    }

    #[test] fn w2_rss_mem_budget_env_var_intersects_tighter_wins() {
        let _guard = crate::pack::tests::env_test_lock().lock().unwrap_or_else(|e| e.into_inner());
        w2_rss_test_env();
        let (prev_b, prev_m) = (std::env::var_os("TURBO_LEAN_MEM_BUDGET_MB"), std::env::var_os("TURBO_LEAN_MAX_MEMORY_MB"));
        // Astra fix 1: a budget supplied via TURBO_LEAN_MEM_BUDGET_MB tighter than BOTH the other
        // env var and the cgroup cap must be honored end to end.
        std::env::set_var("TURBO_LEAN_MEM_BUDGET_MB", "1024"); std::env::set_var("TURBO_LEAN_MAX_MEMORY_MB", "8192");
        assert_eq!(w2_rss_explicit_budget_mb(), Some(1024), "tighter TURBO_LEAN_MEM_BUDGET_MB wins over TURBO_LEAN_MAX_MEMORY_MB");
        assert_eq!(w2_rss_intersect_budgets(w2_rss_explicit_budget_mb(), Some(2048)).map(w2_rss_anon_budget_mb), Some(512), "env budget x cgroup cap, then R-16 anon share");
        std::env::remove_var("TURBO_LEAN_MEM_BUDGET_MB"); assert_eq!(w2_rss_explicit_budget_mb(), Some(8192), "TURBO_LEAN_MAX_MEMORY_MB alone still honored");
        std::env::remove_var("TURBO_LEAN_MAX_MEMORY_MB"); assert_eq!(w2_rss_explicit_budget_mb(), None, "no env budgets -> cgroup/meminfo only");
        w2_rss_restore_env("TURBO_LEAN_MEM_BUDGET_MB", prev_b); w2_rss_restore_env("TURBO_LEAN_MAX_MEMORY_MB", prev_m);
    }

    #[test] fn v5_rss_machine_wide_peer_reservations_and_host_memavailable_admission() {
        let _guard = crate::pack::tests::env_test_lock().lock().unwrap_or_else(|e| e.into_inner());
        w2_rss_test_env();
        let mut st = RssAdmissionState::new(0);
        st.reserve("Local0", 0, 512, false);
        // Zero active workers ALWAYS admit even when peer_reserved_mb saturates the machine budget.
        assert!(st.admit_machine_wide(0, 512, None, Some(95.0), Some(1024), Some(256), 4096, Some(256)));
        // Under a 2048 MiB anon budget: 512 local + 1024 peer + 512 next = 2048 fits, 1025 peer defers.
        assert!(st.admit_machine_wide(1, 512, None, None, Some(2048), None, 1024, None));
        assert!(!st.admit_machine_wide(1, 512, None, None, Some(2048), None, 1025, None));
        // Under cgroup headroom 1600 MiB: 512 local + 512 peer + 512 next = 1536 fits, 600 peer defers.
        assert!(st.admit_machine_wide(1, 512, None, None, None, Some(1600), 512, None));
        assert!(!st.admit_machine_wide(1, 512, None, None, None, Some(1600), 600, None));
        // Unbounded host (no explicit/cgroup budget) uses `w2_rss_anon_budget_mb(host_avail_mb)` (50% of 4096 = 2048 MiB),
        // and critically low `Some(0)` host availability vetoes active>0 dispatches while still admitting active==0 (F3).
        assert!(st.admit_machine_wide(1, 512, None, None, None, None, 1024, Some(4096)));
        assert!(!st.admit_machine_wide(1, 512, None, None, None, None, 1025, Some(4096)));
        assert!(!st.admit_machine_wide(1, 1, None, None, None, None, 0, Some(0)));
        assert!(st.admit_machine_wide(0, 512, None, None, None, None, 0, Some(0)));
        // R2: Fatal-error queue drain retires ONLY queued unstarted jobs, preserving active worker reservations until completion.
        let mut st_drain = RssAdmissionState::new(0);
        for (m, mb) in [("RunA", 768), ("RunB", 768), ("QueC", 512), ("QueD", 512)] { st_drain.reserve(m, 1, mb, false); }
        let mut q = VecDeque::from([("QueC".into(), "k1".into(), 1u64, 2usize, false, 10u64, false), ("QueD".into(), "k2".into(), 1u64, 2usize, false, 9u64, false)]);
        assert_eq!(st_drain.drain_queued_compiles(&mut q), 2);
        assert_eq!(st_drain.reserved_total_mb(), 1536, "running workers' reservations must remain live during fatal drain");
        let _ = st_drain.complete_result("RunA", 1, true, false, None);
        assert_eq!(st_drain.reserved_total_mb(), 768);
        let _ = st_drain.complete_result("RunB", 1, true, false, None);
        assert_eq!(st_drain.reserved_total_mb(), 0);
    }

    #[test] fn w2_rss_catch_job_panic_maps_panic_to_one_failed_completion() {
        // P1#2: a panicking worker body maps to exactly ONE Err("compile worker panicked")
        // (sent as CompileFinished { res: Err(..), peak_rss_kib: None } — reservation released,
        // no deadlock); a non-panicking body passes its value through unchanged.
        assert_eq!(w2_rss_catch_job_panic(|| -> u64 { panic!("boom") }).unwrap_err().to_string(), "compile worker panicked");
        assert_eq!(w2_rss_catch_job_panic(|| 7_u64).unwrap(), 7, "happy path passes through");
    }
}
#[cfg(test)]
mod w2_batch_cas_publish {
    use super::*;

    fn w2_pending(key: &str, tag: &str) -> PendingCasCommit {
        let b = format!("{tag}-payload").into_bytes();
        PendingCasCommit { mod_name: format!("M{key}"), mod_key: format!("w2pub-{key}"), dur_ms: 1, hashed_items: vec![(String::new(), b.clone(), "olean".to_string(), format!(".lake/build/lib/{key}.olean"), b.len() as u64)] }
    }

    /// (1) Mixed `[CacheHit, Leader]` batch: the leader's published entries scatter to its exact
    /// original input index — the old dense `enumerate` scatter panicked (`out[1] = None`) when a
    /// cache hit preceded a leader, and mis-mapped results even where it did not panic.
    #[test]
    fn w2_batch_cas_mixed_hit_leader_scatter_exact_indices() -> Result<()> {
        let dir = std::env::temp_dir().join(format!("w2pub-a-{}", crate::pack::next_tmp_id()));
        let mut store = TurboStore::open(Some(&dir))?;
        let hit = commit_staged_module_cas_batch(&mut store, vec![w2_pending("k0", "a")], "testtc", "trusted", 0)?.remove(0).2;
        let res = commit_staged_module_cas_batch(&mut store, vec![w2_pending("k0", "a"), w2_pending("k1", "b")], "testtc", "trusted", 0)?;
        assert_eq!((res[0].0.as_str(), res[0].2[0].blob_hash.as_str()), ("Mk0", hit[0].blob_hash.as_str()), "input 0 must map to the cache hit's exact outputs");
        assert_eq!((res[1].0.as_str(), res[1].2[0].blob_hash.as_str()), ("Mk1", blake3::hash(b"b-payload").to_hex().to_string().as_str()), "input 1 must map to the leader's own entries");
        drop(store); let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    /// (2) Duplicate action keys in one batch dedupe to the first occurrence's lease (the second
    /// acquire can never `flock` its own held lock) and every input slot mirrors the result.
    #[test]
    fn w2_batch_cas_duplicate_keys_no_self_deadlock_both_slots() -> Result<()> {
        let dir = std::env::temp_dir().join(format!("w2pub-b-{}", crate::pack::next_tmp_id()));
        let mut store = TurboStore::open(Some(&dir))?;
        let res = commit_staged_module_cas_batch(&mut store, vec![w2_pending("dup", "x"), w2_pending("dup", "x")], "testtc", "trusted", 0)?;
        assert_eq!(res.len(), 2, "both input slots populated"); assert_eq!(res[0].2[0].blob_hash, res[1].2[0].blob_hash, "the duplicate mirrors the first occurrence's published entries");
        assert_eq!(res[0].2[0].blob_hash, blake3::hash(b"x-payload").to_hex().to_string());
        assert_eq!(store.conn.query_row("SELECT count(*) FROM actions WHERE action_key='w2pub-dup'", [], |r| r.get::<_, i64>(0))?, 1, "exactly one deduped actions row");
        drop(store); let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    /// (3) Reversed input `[B, A]` acquires unique leases in globally sorted key order `[A, B]`,
    /// so concurrent `[A, B]`/`[B, A]` batches can never take leases in opposing orders.
    #[test]
    fn w2_batch_cas_reversed_input_acquires_sorted_order() {
        let (unique, first_of) = w2_batch_acquire_order(&[w2_pending("k_b", "x"), w2_pending("k_a", "y"), w2_pending("k_b", "x")]);
        assert_eq!(unique, vec![1, 0], "reversed input [B, A] must acquire unique leases in sorted [A(1), B(0)] order");
        assert_eq!(first_of, vec![0, 1, 0], "duplicate index 2 mirrors first occurrence 0 for result scatter");
    }

    #[test]
    fn v4_parallel_cas_batch_verify_matches_and_falls_back_on_mismatch() -> Result<()> {
        let dir = std::env::temp_dir().join(format!("v4parcas-{}", crate::pack::next_tmp_id()));
        fs::create_dir_all(dir.join(".lake/build/lib/lean"))?;
        fs::create_dir_all(dir.join(".lake/build/ir"))?;
        let mk_node = |name: &str, bytes: &[u8]| -> Result<(ModuleNode, Vec<BlobEntry>)> {
            let rel = format!(".lake/build/lib/lean/{name}.olean");
            let irel = format!(".lake/build/lib/lean/{name}.ilean");
            let olean = dir.join(&rel);
            let ilean = dir.join(&irel);
            fs::write(&olean, bytes)?;
            fs::write(&ilean, b"{}")?;
            let node = ModuleNode {
                module_name: name.to_string(), pkg_name: "p".to_string(), pkg_base_name: "p".to_string(),
                target_name: "p".to_string(), is_root_pkg: true, pkg_root: dir.clone(), src_root: dir.clone(),
                src_path: dir.join(format!("{name}.lean")), build_lib_lean_dir: dir.join(".lake/build/lib/lean"),
                build_native_lib_dir: dir.join(".lake/build/lib"), build_ir_dir: dir.join(".lake/build/ir"),
                olean_path: olean, ilean_path: ilean,
                c_path: dir.join(format!(".lake/build/ir/{name}.c")), is_module: false, uses_include_str: false,
                has_prelude: true, needs_c: false, needs_co_export: false, needs_dynlib: false,
                precompile_modules: false, is_exe_target: false, platform_independent: None,
                import_specs: Vec::new(), lean_options: BTreeMap::new(), strong_args: Vec::new(),
                weak_args: Vec::new(), src_blake3: String::new(), public_export_digest: String::new(),
                private_body_digest: String::new(), direct_dag_deps: Vec::new(),
                external_olean_deps: Vec::new(), prebuilt_olean_deps: Vec::new(),
                expected_all_deps: Vec::new(), extern_lib_digests: Vec::new(),
                pkg_config_digest: String::new(), native_unsupported: None, link_unsupported: None,
            };
            let entry = BlobEntry {
                rel_path: rel,
                kind: "olean".to_string(),
                blob_hash: blake3::hash(bytes).to_hex().to_string(),
                size_bytes: bytes.len() as u64,
            };
            let ientry = BlobEntry {
                rel_path: irel,
                kind: "ilean".to_string(),
                blob_hash: blake3::hash(b"{}").to_hex().to_string(),
                size_bytes: 2,
            };
            Ok((node, vec![entry, ientry]))
        };
        let (n1, o1) = mk_node("ModA", b"olean-alpha")?;
        let (n2, mut o2) = mk_node("ModB", b"olean-beta")?;
        o2[0].blob_hash = blake3::hash(b"wrong-bytes").to_hex().to_string();
        let (n3, o3) = mk_node("ModC", b"olean-gamma")?;
        let items = vec![
            (&n1, dir.as_path(), o1.as_slice()),
            (&n2, dir.as_path(), o2.as_slice()),
            (&n3, dir.as_path(), o3.as_slice()),
        ];
        let res = verify_cas_batch_parallel(&items, None, false)?;
        assert_eq!(res.len(), 3);
        assert!(res[0].as_ref().ok().and_then(|o| o.as_ref()).is_some(), "matching ModA must verify");
        assert!(matches!(&res[1], Ok(None)), "mismatched ModB must return Ok(None), not Err");
        assert!(res[2].as_ref().ok().and_then(|o| o.as_ref()).is_some(), "matching ModC must verify");
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn v4_parallel_cas_batch_verify_hardlinked_cross_pkg_locks_no_deadlock() -> Result<()> {
        let base = std::env::temp_dir().join(format!("v4parcas-hl-{}", crate::pack::next_tmp_id()));
        let (pkg_a, pkg_b) = (base.join("pkg_a"), base.join("pkg_b"));
        for p in [&pkg_a, &pkg_b] {
            fs::create_dir_all(p.join(".lake/build/lib/lean"))?;
            fs::create_dir_all(p.join(".lake/build/ir"))?;
        }
        let lock_a = pkg_a.join(".lake/build/.turbo_publish.lock");
        let lock_b = pkg_b.join(".lake/build/.turbo_publish.lock");
        fs::write(&lock_a, b"")?;
        fs::hard_link(&lock_a, &lock_b)?;
        let mk = |pkg: &Path, name: &str, bytes: &[u8]| -> Result<(ModuleNode, Vec<BlobEntry>)> {
            let rel = format!(".lake/build/lib/lean/{name}.olean");
            let irel = format!(".lake/build/lib/lean/{name}.ilean");
            fs::write(pkg.join(&rel), bytes)?;
            fs::write(pkg.join(&irel), b"{}")?;
            let node = ModuleNode {
                module_name: name.to_string(), pkg_name: "p".to_string(), pkg_base_name: "p".to_string(),
                target_name: "p".to_string(), is_root_pkg: true, pkg_root: pkg.to_path_buf(), src_root: pkg.to_path_buf(),
                src_path: pkg.join(format!("{name}.lean")), build_lib_lean_dir: pkg.join(".lake/build/lib/lean"),
                build_native_lib_dir: pkg.join(".lake/build/lib"), build_ir_dir: pkg.join(".lake/build/ir"),
                olean_path: pkg.join(&rel), ilean_path: pkg.join(&irel),
                c_path: pkg.join(format!(".lake/build/ir/{name}.c")), is_module: false, uses_include_str: false,
                has_prelude: true, needs_c: false, needs_co_export: false, needs_dynlib: false,
                precompile_modules: false, is_exe_target: false, platform_independent: None,
                import_specs: Vec::new(), lean_options: BTreeMap::new(), strong_args: Vec::new(),
                weak_args: Vec::new(), src_blake3: String::new(), public_export_digest: String::new(),
                private_body_digest: String::new(), direct_dag_deps: Vec::new(),
                external_olean_deps: Vec::new(), prebuilt_olean_deps: Vec::new(),
                expected_all_deps: Vec::new(), extern_lib_digests: Vec::new(),
                pkg_config_digest: String::new(), native_unsupported: None, link_unsupported: None,
            };
            Ok((node, vec![
                BlobEntry { rel_path: rel, kind: "olean".to_string(), blob_hash: blake3::hash(bytes).to_hex().to_string(), size_bytes: bytes.len() as u64 },
                BlobEntry { rel_path: irel, kind: "ilean".to_string(), blob_hash: blake3::hash(b"{}").to_hex().to_string(), size_bytes: 2 },
            ]))
        };
        let (na, oa) = mk(&pkg_a, "ModA", b"aa")?;
        let (nb, ob) = mk(&pkg_b, "ModB", b"bb")?;
        let res = verify_cas_batch_parallel(&[(&na, pkg_a.as_path(), oa.as_slice()), (&nb, pkg_b.as_path(), ob.as_slice())], None, false)?;
        assert!(matches!(&res[0], Ok(Some(_))));
        assert!(matches!(&res[1], Ok(Some(_))));
        let _ = fs::remove_dir_all(&base);
        Ok(())
    }

    #[test]
    fn v4_parallel_cas_lookup_propagates_one_shot_primary_error() {
        let mut calls = 0usize;
        let err = lookup_normal_cas_action_with("primary", Some("fallback_c"), |k| {
            calls += 1;
            if calls == 1 {
                assert_eq!(k, "primary");
                Err(anyhow::anyhow!("transient sqlite error"))
            } else {
                Ok(Some(Vec::new()))
            }
        });
        assert!(err.is_err(), "one-shot primary lookup error must propagate immediately");
        assert_eq!(calls, 1, "must never fall through to fallback_c after primary Err");
    }
}
