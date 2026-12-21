//! Incremental theorem-level (`--decl`), file-level, and directory-wide (`check <dir>`)
//! verification with `/dev/shm` stat-split singleflight, local Zygote CoW prefix reuse,
//! and cross-file coalesced shard batching.

mod diagnostics;
mod directory;
mod identity;
mod remote;
mod single_decl;
mod single_file;
#[cfg(test)]
mod tests;

use anyhow::{Context, Result};
use std::collections::HashMap;
use std::fs;
use std::path::{Path, PathBuf};
#[cfg(test)]
use std::process::Command;
use std::time::Instant;

use crate::db;
use crate::db::TurboStore;
use crate::lake_build::{
    collect_lean_files, compute_imported_olean_interface_hashes, compute_single_stat_hash,
    detect_toolchain, shm_file_splits_dir, split_and_audit_cached, write_shm_cached_split,
    ShmCachedFileSplit, ShmCachedSplitRow,
};
use crate::pr_verify::{try_fast_split_single_file, try_fast_split_single_file_from_path};
use crate::splitter::{self, split_lean_source};

pub use diagnostics::{
    extract_goal_state, extract_mismatch_diagnostics, lean4_error_hints, truncate_at_char_boundary,
};
pub(crate) use identity::{
    confirm_decl_identity, confirm_decl_identity_with_budget,
    confirm_file_decl_identities_with_budget, confirm_file_decl_identities_with_extra_dirs,
    create_readonly_private_file, freeze_private_dir, resolve_scope_identities, stage_isolated_module_artifacts,
    thaw_private_dir_tree, verified_private_temp_scratch_base, PrivateScratchDir,
};
#[cfg(test)]
pub(crate) use identity::{
    confirm_decl_identity_with_trust, create_private_file, read_single_isolated_olean,
};
pub use remote::try_stateless_remote_check;
use single_decl::store_has_provenanced_subshard;
#[cfg(test)]
pub(crate) use single_decl::{compute_fission_store_key, compute_fission_store_key_with_args};

use directory::check_directory;
use remote::resolve_check_project_and_target;
use single_decl::check_single_decl;
use single_file::check_single_file;

/// The project directory `turbo-lean check <file>` runs in: `--project-dir`, or, when that is
/// the default `.`, the Lean project containing `file`.
pub(crate) fn check_project_dir(file: &Path, project_dir: &Path) -> PathBuf {
    resolve_check_project_and_target(file, project_dir).0
}

/// Cheap static gates run before the proof worker build, import hydration and replay (#815):
/// a project with a lakefile whose target imports anything must resolve its Lake config (the
/// import freshness gate needs it anyway), and `--decl` must name a declaration of the file or
/// of its workspace imports. Anything the splitter cannot decide (ambiguous scopes) is left to
/// the full check, so this only rejects what `check` would reject after the replay.
pub(crate) fn check_static_preflight(
    file: &Path,
    project_dir: &Path,
    decl: Option<&str>,
) -> Result<()> {
    let (canon_dir, resolved_file) = resolve_check_project_and_target(file, project_dir);
    let Ok(src) = fs::read_to_string(&resolved_file) else {
        return Ok(());
    };
    let split = split_lean_source(&src, &[]);
    let has_lakefile = ["lakefile.lean", "lakefile.toml"]
        .iter()
        .any(|name| canon_dir.join(name).is_file());
    if has_lakefile
        && !crate::module_builder::parse_header_imports(&split.imports_header).is_empty()
    {
        crate::module_builder::resolve_project_config(&canon_dir).with_context(|| {
            format!(
                "Failed to resolve Lean options and workspace configuration in {}",
                canon_dir.display()
            )
        })?;
    }
    let Some(target) = decl else {
        return Ok(());
    };
    let in_file = splitter::find_decl_shard_index(&split.shards, target);
    if split.has_ambiguous_scope || !matches!(in_file, Ok(None)) {
        return Ok(());
    }
    let mut needs_lean = false;
    let imported =
        resolve_workspace_imported_decl_submodule(&canon_dir, &resolved_file, target, |_, _, _| {
            needs_lean = true;
            anyhow::bail!("deferred to the full check")
        });
    if needs_lean || !matches!(imported, Ok(None)) {
        return Ok(());
    }
    anyhow::bail!(decl_not_found_message(target, file, &split.shards))
}

/// The `--decl` miss error, with up to 3 nearby declaration names of the file: a name that
/// differs by leading namespaces (`Nat.add_comm` / `Chapter2.Nat.add_comm`), then the same last
/// component, then the smallest edit distance of the last component.
pub(crate) fn decl_not_found_message(
    target: &str,
    file: &Path,
    shards: &[splitter::TheoremShard],
) -> String {
    let last = |name: &str| name.rsplit('.').next().unwrap_or(name).to_string();
    let bare = target.trim_start_matches("_root_.");
    let target_last = last(bare);
    let max_distance = 2 + (target_last.chars().count() / 3).max(1);
    let mut ranked: Vec<(usize, &str)> = shards
        .iter()
        .map(|shard| shard.decl_name())
        .filter_map(|name| {
            let rank = if name.ends_with(&format!(".{bare}")) || bare.ends_with(&format!(".{name}"))
            {
                0
            } else if last(name) == target_last {
                1
            } else {
                2 + edit_distance(&last(name), &target_last)
            };
            (rank <= max_distance).then_some((rank, name))
        })
        .collect();
    ranked.sort();
    ranked.dedup_by(|a, b| a.1 == b.1);
    ranked.truncate(3);
    let mut msg = format!(
        "Declaration `{target}` not found in {} (found {} theorem shards)",
        file.display(),
        shards.len()
    );
    if !ranked.is_empty() {
        let names: Vec<String> = ranked.iter().map(|(_, n)| format!("`{n}`")).collect();
        msg.push_str(&format!("; did you mean {}?", names.join(", ")));
    }
    msg
}

fn edit_distance(a: &str, b: &str) -> usize {
    let b: Vec<char> = b.chars().collect();
    let mut row: Vec<usize> = (0..=b.len()).collect();
    for (i, ca) in a.chars().enumerate() {
        let mut diag = row[0];
        row[0] = i + 1;
        for (j, cb) in b.iter().enumerate() {
            let next = (diag + usize::from(ca != *cb))
                .min(row[j] + 1)
                .min(row[j + 1] + 1);
            diag = row[j + 1];
            row[j + 1] = next;
        }
    }
    row[b.len()]
}

pub(crate) fn make_shard_receipt_bytes(
    decl: &str,
    prefix_env_hash: &str,
    stmt_hash: &str,
    proof_hash: &str,
    verified_at: i64,
) -> Result<Vec<u8>> {
    make_attested_shard_receipt_bytes(
        decl,
        prefix_env_hash,
        stmt_hash,
        proof_hash,
        verified_at,
        None,
    )
}

pub(crate) fn make_attested_shard_receipt_bytes(
    decl: &str,
    prefix_env_hash: &str,
    stmt_hash: &str,
    proof_hash: &str,
    verified_at: i64,
    kernel_type_hash: Option<&str>,
) -> Result<Vec<u8>> {
    let mut obj = serde_json::json!({
        "decl": decl,
        "prefix_env_hash": prefix_env_hash,
        "stmt_hash": stmt_hash,
        "proof_hash": proof_hash,
        "verified_at": verified_at,
        "scanner_version": crate::zygote::ZYGOTE_SCANNER_VERSION,
        "replay_version": crate::zygote::ZYGOTE_REPLAY_VERSION
    });
    if let Some(kth) = kernel_type_hash {
        obj["kernel_type_hash"] = serde_json::Value::String(kth.to_string());
    }
    Ok(serde_json::to_vec(&obj)?)
}

pub(super) fn cache_shm_stat_split_with_prefix(
    store: &TurboStore,
    canon_file: &Path,
    src_b3: &str,
    split: &splitter::SplitResult,
    prefix_src: String,
    dep_hashes: Vec<String>,
) {
    if let Ok(meta) = fs::metadata(canon_file) {
        let (ms, mn, sz) = TurboStore::extract_file_stat_tuple(&meta);
        let pk = canon_file.to_string_lossy();
        let st_hash = compute_single_stat_hash(&pk, ms, mn, sz);
        let st_path = shm_file_splits_dir(store).join(format!("st_{}.json", &st_hash[..24]));
        write_shm_cached_split(
            &st_path,
            ShmCachedSplitRow {
                split_key: TurboStore::compute_file_split_key_from_src_hash(src_b3),
                src_blake3: src_b3.to_string(),
                split,
                prefix_src,
                known_modified: false,
                dep_hashes,
            },
        );
    }
}

fn cache_shm_stat_split(
    store: &TurboStore,
    canon_file: &Path,
    active_src: &str,
    split: &splitter::SplitResult,
    dep_hashes: Vec<String>,
) {
    let src_b3 = blake3::hash(active_src.as_bytes()).to_hex().to_string();
    cache_shm_stat_split_with_prefix(store, canon_file, &src_b3, split, String::new(), dep_hashes);
}

fn default_parallel_jobs(jobs: Option<usize>) -> usize {
    match jobs {
        Some(j) => j.max(1),
        None => {
            let governor = crate::shm_cache::MemoryBudgetGovernor::detect();
            if governor.is_low_memory_mode() {
                governor.recommended_parallel_workers(512)
            } else {
                std::thread::available_parallelism()
                    .map(|n| n.get())
                    .unwrap_or(4)
            }
            .max(1)
        }
    }
}

/// Execute `turbo-lean check` in-process and return the structured JSON value without printing to stdout.
#[cfg(test)]
#[allow(clippy::too_many_arguments)]
pub fn run_check_command_value(
    store: &mut TurboStore,
    db_warm_on_open: bool,
    file: PathBuf,
    decl: Option<String>,
    project_dir: PathBuf,
    jobs: Option<usize>,
    parallel_shards: bool,
    remote_http: Option<String>,
) -> Result<serde_json::Value> {
    crate::module_builder::reset_lake_inputs_tag_memo();
    run_check_command_inner(
        store,
        db_warm_on_open,
        false,
        false,
        false,
        file,
        decl,
        project_dir,
        jobs,
        parallel_shards,
        remote_http,
        false,
    )
}

/// Evaluate `turbo-lean check` in-process (`emit_stdout: false`) and return its JSON payload.
pub fn evaluate_check_command_value(
    store: &mut TurboStore,
    file: PathBuf,
    decl: Option<String>,
    project_dir: PathBuf,
) -> Result<serde_json::Value> {
    crate::module_builder::reset_lake_inputs_tag_memo();
    run_check_command_inner(
        store,
        true,
        false,
        false,
        false,
        file,
        decl,
        project_dir,
        None,
        true,
        None,
        false,
    )
}

/// Execute `turbo-lean check` on a directory, a single file, or a specific `--decl` theorem.
#[allow(clippy::too_many_arguments)]
pub fn run_check_command(
    store: &mut TurboStore,
    db_warm_on_open: bool,
    json_output: bool,
    file: PathBuf,
    decl: Option<String>,
    project_dir: PathBuf,
    jobs: Option<usize>,
    parallel_shards: bool,
    remote_http: Option<String>,
) -> Result<()> {
    run_check_command_with_options(
        store,
        db_warm_on_open,
        json_output,
        file,
        decl,
        project_dir,
        jobs,
        parallel_shards,
        remote_http,
        false,
        false,
    )
}

#[cfg(test)]
#[allow(clippy::too_many_arguments)]
pub fn run_check_command_with_opts(
    store: &mut TurboStore,
    db_warm_on_open: bool,
    json_output: bool,
    file: PathBuf,
    decl: Option<String>,
    project_dir: PathBuf,
    jobs: Option<usize>,
    parallel_shards: bool,
    remote_http: Option<String>,
    emit_olean: bool,
) -> Result<()> {
    run_check_command_with_options(
        store,
        db_warm_on_open,
        json_output,
        file,
        decl,
        project_dir,
        jobs,
        parallel_shards,
        remote_http,
        emit_olean,
        false,
    )
}

#[allow(clippy::too_many_arguments)]
pub fn run_check_command_with_options(
    store: &mut TurboStore,
    db_warm_on_open: bool,
    json_output: bool,
    file: PathBuf,
    decl: Option<String>,
    project_dir: PathBuf,
    jobs: Option<usize>,
    parallel_shards: bool,
    remote_http: Option<String>,
    emit_olean: bool,
    allow_sorry: bool,
) -> Result<()> {
    // One top-level command, one Lake-input memo window.
    crate::module_builder::reset_lake_inputs_tag_memo();
    run_check_command_inner(
        store,
        db_warm_on_open,
        json_output,
        true,
        emit_olean,
        file,
        decl,
        project_dir,
        jobs,
        parallel_shards,
        remote_http,
        allow_sorry,
    )
    .map(|_| ())
}

fn prepare_check_imports(
    store: &mut TurboStore,
    root: &Path,
    file: &PathBuf,
    allow_sorry: bool,
    jobs: Option<usize>,
) -> Result<()> {
    let files = std::slice::from_ref(file);
    let build_missing = !crate::lake_build::worktree_auto_link_disabled(root)
        && crate::lake_build::has_lake_config(root);
    let result = crate::lake_build::ensure_project_imports_fresh_for_check_with_options(
        root, files, build_missing, jobs,
    ).and_then(|_| crate::module_builder::ensure_imported_oleans_replayed_with_options(
        store, root, files, allow_sorry,
    ));
    if result.is_err() && allow_sorry {
        crate::lake_build::purge_sorry_artifacts_after_allow_sorry_failure(root, files);
    }
    result.map(|_| ())
}

fn resolve_workspace_imported_decl_submodule(
    canon_dir: &Path,
    initial_file: &Path,
    target_decl: &str,
    mut resolve: impl FnMut(&Path, &str, &mut splitter::SplitResult) -> Result<()>,
) -> Result<Option<PathBuf>> {
    let Ok(initial_src) = fs::read_to_string(initial_file) else {
        return Ok(None);
    };
    // A matching short name is only a reason to ask Lean. Resolve all
    // plausible candidates before selecting a module or declaring a tie.
    let mut candidate = |file: &Path, src: &str, split: &mut splitter::SplitResult| -> Result<bool> {
        if split.has_ambiguous_scope {
            let target = splitter::host_name_components(target_decl.trim_start_matches("_root_."));
            if !split.shards.iter().any(|sh| {
                let name = splitter::host_name_components(sh.name.trim_start_matches("_root_."));
                name.ends_with(&target) || target.ends_with(&name)
            }) {
                return Ok(false);
            }
            resolve(file, src, split)?;
        }
        Ok(splitter::find_decl_shard_index(&split.shards, target_decl)?.is_some())
    };
    let mut initial_split = split_lean_source(&initial_src, &[]);
    if candidate(initial_file, &initial_src, &mut initial_split)? {
        return Ok(None);
    }
    let root_pkg_opt = crate::module_builder::optional_package_config(canon_dir)
        .ok()
        .flatten();
    let resolve_mod_src = |mod_name: &str| -> Option<PathBuf> {
        if mod_name == "Init" {
            return None;
        }
        if let Some(ref pkg) = root_pkg_opt {
            if let Some(spec) =
                crate::module_builder::resolve_module_in_package(pkg, true, mod_name)
            {
                if spec.src_path.is_file() {
                    return Some(spec.src_path);
                }
            }
        }
        let rel_slash = crate::module_builder::module_name_to_rel_slash(mod_name);
        crate::lake_build::resolve_project_lean_source(canon_dir, &rel_slash).or_else(|| {
            let direct = canon_dir.join(format!("{rel_slash}.lean"));
            direct.is_file().then_some(direct)
        })
    };

    let mut queue = std::collections::VecDeque::new();
    let mut visited = std::collections::HashSet::new();
    let initial_canon = initial_file
        .canonicalize()
        .unwrap_or_else(|_| initial_file.to_path_buf());
    visited.insert(initial_canon);
    for imp in crate::module_builder::parse_header_imports(&initial_split.imports_header) {
        if let Some(p) = resolve_mod_src(&imp) {
            let cp = p.canonicalize().unwrap_or_else(|_| p.clone());
            if visited.insert(cp) {
                queue.push_back(p);
            }
        }
    }

    let mut found = None;
    while let Some(cand_path) = queue.pop_front() {
        let Ok(cand_src) = fs::read_to_string(&cand_path) else {
            continue;
        };
        let mut cand_split = split_lean_source(&cand_src, &[]);
        if candidate(&cand_path, &cand_src, &mut cand_split)? {
            anyhow::ensure!(
                found.is_none(),
                "Ambiguous declaration `{target_decl}` in imported modules: {} and {}",
                found
                    .as_ref()
                    .map_or_else(String::new, |p: &PathBuf| p.display().to_string()),
                cand_path.display()
            );
            found = Some(cand_path.clone());
        }
        for imp in crate::module_builder::parse_header_imports(&cand_split.imports_header) {
            if let Some(p) = resolve_mod_src(&imp) {
                let cp = p.canonicalize().unwrap_or_else(|_| p.clone());
                if visited.insert(cp) {
                    queue.push_back(p);
                }
            }
        }
    }
    Ok(found)
}

fn file_suffix_after_prefix_is_comment_only(canon_file: &Path, prefix_len: usize) -> bool {
    let Ok(bytes) = fs::read(canon_file) else {
        return false;
    };
    if prefix_len >= bytes.len() {
        return true;
    }
    let Ok(suffix_str) = std::str::from_utf8(&bytes[prefix_len..]) else {
        return false;
    };
    splitter::strip_lean_comments(suffix_str).trim().is_empty()
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn run_check_command_inner(
    store: &mut TurboStore,
    db_warm_on_open: bool,
    json_output: bool,
    emit_stdout: bool,
    emit_olean: bool,
    mut file: PathBuf,
    decl: Option<String>,
    project_dir: PathBuf,
    jobs: Option<usize>,
    parallel_shards: bool,
    remote_http: Option<String>,
    allow_sorry: bool,
) -> Result<serde_json::Value> {
    if emit_olean && decl.is_some() {
        anyhow::bail!(
            "`--emit-olean` cannot be combined with `--decl` (must check a full module file)"
        );
    }
    crate::module_builder::ensure_caller_lean_path_utf8()?;
    let phase_timer = crate::phase_timing::active_phase_timer().unwrap_or_default();
    let _phase_guard = crate::phase_timing::activate_phase_timer(&phase_timer);
    let setup_started = Instant::now();
    check_static_preflight(&file, &project_dir, decl.as_deref())?;
    let _lifecycle = crate::zygote::lifecycle_lock(false)?;
    let t0 = phase_timer.started_at();
    let (canon_dir, mut resolved_file) = resolve_check_project_and_target(&file, &project_dir);
    // Every mode may refresh imports, purge artifacts or recheck dependents: check all
    // outputs those can touch before any of them, any elaboration, or any CAS write.
    crate::lake_build::validate_check_layout(&crate::lake_build::check_lake_root(&canon_dir, &resolved_file))?;
    crate::module_builder::try_project_lake_inputs_tag(&canon_dir)?;
    let toolchain = detect_toolchain(&canon_dir);
    let mut kernel_prov = crate::kernel::resolve_kernel_engine_in_workspace(
        crate::kernel::resolve_kernel_selection_from_env(None)?,
        &toolchain,
        emit_olean.then_some(canon_dir.as_path()),
    )?;
    // The run's one kernel decision about its remote: every arm below, and every sub-run a
    // directory starts, reads this binding, so a declined remote is no remote at all.
    let remote_http = remote_for_kernel(remote_http, &kernel_prov, &file);

    if resolved_file.is_dir() && decl.is_none() {
        if emit_olean {
            anyhow::bail!(
                "`--emit-olean` requires a single `.lean` module file, not directory `{}`",
                resolved_file.display()
            );
        }
        phase_timer.record_span_since("setup", setup_started);
        return {
            let dir_res = check_directory(
                store,
                json_output,
                emit_stdout && !json_output,
                &kernel_prov,
                &t0,
                &file,
                &resolved_file,
                &canon_dir,
                &toolchain,
                jobs,
                remote_http.as_deref(),
                allow_sorry,
            );
            if dir_res.is_err() && allow_sorry {
                let dir_files = collect_lean_files(&resolved_file);
                crate::lake_build::purge_sorry_artifacts_after_allow_sorry_failure(
                    &canon_dir, &dir_files,
                );
            }
            let mut out_json = dir_res?;
            debug_assert_receipts_fields(&out_json);
            phase_timer.attach_to_json(&mut out_json);
            if emit_stdout && json_output {
                println!("{}", serde_json::to_string_pretty(&out_json)?);
            }
            Ok(out_json)
        };
    }

    if let Some(target_decl) = decl.as_deref() {
        if resolved_file.is_file() {
            if let Some(sub_path) =
                resolve_workspace_imported_decl_submodule(
                    &canon_dir, &resolved_file, target_decl, |path, src, sp| {
                        anyhow::ensure!(sp.hygiene.is_clean_or_deferred_to_kernel_gate()
                            || (allow_sorry && sp.hygiene.is_clean_modulo_sorry()),
                            "Uncertifiable extension module {}", path.display());
                        prepare_check_imports(store, &canon_dir, &path.canonicalize()?, allow_sorry, jobs)?;
                        resolve_scope_identities(src, &mut sp.shards, &canon_dir, path, false, allow_sorry, &[], Some(t0))?;
                        Ok(())
                    },
                )?
            {
                file = sub_path
                    .strip_prefix(&canon_dir)
                    .map(PathBuf::from)
                    .unwrap_or_else(|_| sub_path.clone());
                resolved_file = sub_path;
            }
        }
    }

    let canon_resolved_initial = resolved_file
        .canonicalize()
        .unwrap_or_else(|_| resolved_file.clone());
    phase_timer.record_span_since("setup", setup_started);
    if canon_resolved_initial.is_file() && !emit_olean {
        crate::lake_build::ensure_no_statement_changes_for_check(&canon_dir, &resolved_file)?;
    }
    if canon_resolved_initial.is_file() {
        let hygiene_started = Instant::now();
        if !allow_sorry {
            let hygiene = crate::module_builder::load_source_analysis_cached(&canon_resolved_initial)
                .map(|an| an.hygiene.clone())
                .or_else(|_| crate::module_builder::load_source_hygiene_cached(&canon_resolved_initial))
                .or_else(|_| {
                    let s = fs::read_to_string(&canon_resolved_initial)?;
                    Ok::<_, anyhow::Error>(splitter::audit_hygiene(&splitter::strip_lean_comments(&s)))
                })?;
            if !hygiene.is_clean_or_deferred_to_kernel_gate() {
                let source = fs::read_to_string(&canon_resolved_initial)?;
                let violations = if let Some(target) = decl.as_deref() {
                    let split = split_lean_source(&source, &[]);
                    if split.has_ambiguous_scope {
                        hygiene.disallowed_items()
                    } else if let Some(idx) = splitter::find_decl_shard_index(&split.shards, target)? {
                        let cone = single_decl::audited_cone_source(&source, &split.shards[idx])?;
                        single_decl::cone_hygiene(&cone).disallowed_items()
                    } else {
                        Vec::new()
                    }
                } else {
                    hygiene.disallowed_items()
                };
                let violations: Vec<_> = violations
                    .into_iter()
                    .filter(|v| {
                        !splitter::HygieneReport {
                            flagged_items: vec![v.clone()],
                            ..Default::default()
                        }
                        .is_clean_or_deferred_to_kernel_gate()
                    })
                    .collect();
                anyhow::ensure!(
                    violations.is_empty(),
                    "Soundness hygiene violation in {}: {}",
                    file.display(),
                    violations.join(", ")
                );
            }
        }
        phase_timer.record_span_since("split_and_hygiene", hygiene_started);
        let import_started = Instant::now();
        crate::phase_timing::set_check_activity("refreshing upstream imports");
        prepare_check_imports(store, &canon_dir, &canon_resolved_initial, allow_sorry, jobs)?;
        crate::phase_timing::set_check_activity("");
        phase_timer.record_span_since("import_refresh", import_started);
    }
    let _lean_phase = crate::zygote::LeanPhaseGuard::start();
    let split_started = Instant::now();
    let file_stat_tuple: Option<(i64, i64, i64)> = fs::metadata(&canon_resolved_initial)
        .ok()
        .map(|m| TurboStore::extract_file_stat_tuple(&m));

    let splits_dir = shm_file_splits_dir(store);
    let st_paths_opt = file_stat_tuple.map(|(ms, mn, sz)| {
        let pk = canon_resolved_initial.to_string_lossy();
        let st_hash = compute_single_stat_hash(&pk, ms, mn, sz);
        let st_path = splits_dir.join(format!("st_{}.json", &st_hash[..24]));
        let lock_path = splits_dir.join(format!("st_{}.lock", &st_hash[..24]));
        (st_path, lock_path)
    });

    let disk_spill_dir = store.root.join("disk_spill");
    let read_valid_stat_split = |st_path: &Path| -> Option<ShmCachedFileSplit> {
        crate::shm_cache::read_shm_or_disk_spill(st_path, Some(&disk_spill_dir))
            .and_then(|bytes| serde_json::from_slice::<ShmCachedFileSplit>(&bytes).ok())
            .filter(|c| {
                compute_imported_olean_interface_hashes(&c.split.imports_header, &canon_dir, None)
                    == c.dep_hashes
                    && (!c.src_blake3.is_empty()
                        || (!c.prefix_src.is_empty()
                            && file_suffix_after_prefix_is_comment_only(
                                &canon_resolved_initial,
                                c.prefix_src.len(),
                            )))
            })
    };
    let mut stat_cached_entry = st_paths_opt
        .as_ref()
        .and_then(|(st_path, _)| read_valid_stat_split(st_path));

    let mut held_split_lock: Option<crate::shm_cache::FlockGuard> = None;
    if stat_cached_entry.is_none() {
        if let Some((ref st_path, ref lock_path)) = st_paths_opt {
            if let Ok(Some(g)) = crate::shm_cache::acquire_flock(lock_path, true, true) {
                held_split_lock = Some(g);
            } else if let Ok(_sh) = crate::shm_cache::acquire_flock(lock_path, false, false) {
                stat_cached_entry = read_valid_stat_split(st_path);
            }
        }
    }

    let mut known_modified_vs_head = false;
    let (mut src, mut cached_file_blake3, mut split, single_split_hits) = if let Some(c) =
        stat_cached_entry
    {
        known_modified_vs_head = c.known_modified;
        let cb3 = (!c.src_blake3.is_empty()).then_some(c.src_blake3);
        (c.prefix_src, cb3, c.split, 1usize)
    } else if let Some((pref_src, fast_sp, 0, fast_deps)) = file_stat_tuple
        .filter(|(_, _, sz)| *sz > 64 * 1024)
        .and_then(|(_, _, sz)| {
            try_fast_split_single_file_from_path(
                store,
                &canon_dir,
                &canon_resolved_initial,
                sz,
                &toolchain,
            )
        })
        .filter(|(pref_src, _, _, _)| {
            file_suffix_after_prefix_is_comment_only(&canon_resolved_initial, pref_src.len())
        })
    {
        known_modified_vs_head = true;
        if let Some((ref st_path, _)) = st_paths_opt {
            // Through the shm-split persist gate's single-row entrance.
            write_shm_cached_split(
                st_path,
                ShmCachedSplitRow {
                    split_key: String::new(),
                    src_blake3: String::new(),
                    split: &fast_sp,
                    prefix_src: pref_src.clone(),
                    known_modified: true,
                    dep_hashes: fast_deps,
                },
            );
        }
        (pref_src, None, fast_sp, 0usize)
    } else {
        let mut loaded_src = fs::read_to_string(&resolved_file)
            .with_context(|| format!("Failed to read {}", resolved_file.display()))?;
        let dep_hashes = compute_imported_olean_interface_hashes(&loaded_src, &canon_dir, None);
        let mut opt_src_b3: Option<String> = None;
        let (sp, hits) = if loaded_src.len() <= 64 * 1024 {
            let sp = split_lean_source(&loaded_src, &dep_hashes);
            let src_b3 = blake3::hash(loaded_src.as_bytes()).to_hex().to_string();
            if let Some((ref st_path, _)) = st_paths_opt {
                write_shm_cached_split(
                    st_path,
                    ShmCachedSplitRow {
                        split_key: TurboStore::compute_file_split_key_from_src_hash(&src_b3),
                        src_blake3: src_b3.clone(),
                        split: &sp,
                        prefix_src: String::new(),
                        known_modified: false,
                        dep_hashes: dep_hashes.clone(),
                    },
                );
            }
            opt_src_b3 = Some(src_b3);
            (sp, usize::from(db_warm_on_open))
        } else if let Some(fast_res) = try_fast_split_single_file(
            store,
            &canon_dir,
            &canon_resolved_initial,
            &loaded_src,
            &toolchain,
            &dep_hashes,
        )
        .filter(|(_, _, cur_prefix_len)| {
            *cur_prefix_len >= loaded_src.len()
                || splitter::strip_lean_comments(&loaded_src[*cur_prefix_len..])
                    .trim()
                    .is_empty()
        }) {
            if fast_res.1 == 0 {
                known_modified_vs_head = true;
            }
            if let Some((ref st_path, _)) = st_paths_opt {
                let (src_b3, pref_src) = if fast_res.1 > 0 {
                    (
                        blake3::hash(loaded_src.as_bytes()).to_hex().to_string(),
                        String::new(),
                    )
                } else {
                    (String::new(), loaded_src[..fast_res.2].to_string())
                };
                if !src_b3.is_empty() {
                    opt_src_b3 = Some(src_b3.clone());
                }
                let split_key = if src_b3.is_empty() {
                    String::new()
                } else {
                    TurboStore::compute_file_split_key_from_src_hash(&src_b3)
                };
                write_shm_cached_split(
                    st_path,
                    ShmCachedSplitRow {
                        split_key,
                        src_blake3: src_b3,
                        split: &fast_res.0,
                        prefix_src: pref_src,
                        known_modified: fast_res.1 == 0,
                        dep_hashes: dep_hashes.clone(),
                    },
                );
            }
            if fast_res.2 > 0 && fast_res.2 < loaded_src.len() {
                loaded_src.truncate(fast_res.2);
            }
            (fast_res.0, fast_res.1)
        } else {
            let src_b3 = blake3::hash(loaded_src.as_bytes()).to_hex().to_string();
            let split_key =
                crate::lake_build::compute_file_split_key_with_deps(&src_b3, &dep_hashes);
            let fk_path = crate::lake_build::shm_file_splits_dir(store)
                .join(format!("fk_{}.json", &split_key[..24]));
            let (sp, hits) = if let Some(sp) = crate::shm_cache::read_staging_nofollow(&fk_path)
                .and_then(|b| serde_json::from_slice::<splitter::SplitResult>(&b).ok())
            {
                (sp, 1usize)
            } else {
                let (mut single_parsed, hits) =
                    split_and_audit_cached(store, &[(resolved_file.clone(), loaded_src.clone())])?;
                (
                    single_parsed
                        .pop()
                        .map(|(_, _, sp)| sp)
                        .unwrap_or_else(|| split_lean_source(&loaded_src, &dep_hashes)),
                    hits,
                )
            };
            if let Some((ref st_path, _)) = st_paths_opt {
                write_shm_cached_split(
                    st_path,
                    ShmCachedSplitRow {
                        split_key,
                        src_blake3: src_b3.clone(),
                        split: &sp,
                        prefix_src: String::new(),
                        known_modified: false,
                        dep_hashes: dep_hashes.clone(),
                    },
                );
            }
            opt_src_b3 = Some(src_b3);
            (sp, hits)
        };
        (loaded_src, opt_src_b3, sp, hits)
    };

    drop(held_split_lock);
    phase_timer.record_span_since("split_and_hygiene", split_started);

    let decl_mode = decl.is_some();
    let res_or_err: Result<serde_json::Value> = (|| {
        if let Some(target_decl) = decl.as_deref().filter(|_| !split.has_ambiguous_scope) {
            check_single_decl(
                store,
                db_warm_on_open,
                json_output,
                emit_stdout && !json_output,
                &kernel_prov,
                &t0,
                &file,
                &resolved_file,
                &canon_resolved_initial,
                &canon_dir,
                &toolchain,
                target_decl,
                src,
                &mut cached_file_blake3,
                &mut split,
                known_modified_vs_head,
                single_split_hits,
                remote_http.as_deref(),
                allow_sorry,
            )
        } else {
            if emit_olean {
                anyhow::ensure!(
                    !allow_sorry,
                    "`--emit-olean` cannot be combined with `--allow-sorry`"
                );
            }
            let defer_engine_shards = emit_olean && kernel_prov.shard_cache_digest().is_some();
            let mut deferred_shards: Vec<single_file::DeferredShardPublish> = Vec::new();
            let mut out_json = check_single_file(
                store,
                db_warm_on_open,
                json_output,
                emit_stdout && !emit_olean && !json_output,
                &kernel_prov,
                &t0,
                &file,
                &resolved_file,
                &canon_resolved_initial,
                &canon_dir,
                &toolchain,
                &mut src,
                cached_file_blake3.as_deref(),
                &split,
                single_split_hits,
                jobs,
                parallel_shards,
                remote_http.as_deref(),
                allow_sorry,
                defer_engine_shards.then_some(&mut deferred_shards),
                decl.as_deref(),
            )?;
            if emit_olean {
                let emit_olean_started = Instant::now();
                anyhow::ensure!(
                    !crate::lake_build::worktree_auto_link_disabled(&canon_dir),
                    "Worktree opt-out prevents `--emit-olean` from writing `.lake/build` artifacts in {}",
                    canon_dir.display()
                );
                anyhow::ensure!(
                    split.hygiene.is_clean_for_certification(),
                    "Refusing `--emit-olean` for `{}`: source is not clean for certification (contains sorry/axiom/weakening directives)",
                    file.display()
                );
                let cfg = crate::module_builder::resolve_project_config(&canon_dir).with_context(
                    || {
                        format!(
                            "`--emit-olean` requires a valid Lake workspace in {}",
                            canon_dir.display()
                        )
                    },
                )?;
                let (target_spec, mod_spec) =
                    crate::module_builder::resolve_lean_file_to_workspace_target(
                        &cfg,
                        &canon_resolved_initial,
                    )
                    .ok_or_else(|| {
                        anyhow::anyhow!(
                            "`--emit-olean` could not resolve `{}` to a Lake library/executable module in `{}`",
                            file.display(),
                            canon_dir.display()
                        )
                    })?;
                let olean_path = mod_spec.build_lib_lean_dir.join(format!(
                    "{}.olean",
                    crate::module_builder::module_name_to_rel_slash(&mod_spec.module_name)
                ));
                crate::lake_build::recheck_dependents_if_nonlocal(
                    store,
                    &canon_dir,
                    &resolved_file,
                )?;
                // Re-run `build_project_modules_native` after any Lake dependent refresh so the target's
                // `.turbo_verified_sources.json` entry (`kernel_audited = true` + exact `.olean` digest)
                // stays synchronized with the final on-disk artifact set.
                let build_rep = crate::module_builder::build_project_modules_native(
                    store,
                    &canon_dir,
                    std::slice::from_ref(&target_spec),
                    "trusted",
                    1,
                    false,
                    true,
                    None,
                )?;
                let built_count = build_rep.modules_compiled
                    + build_rep.modules_cached
                    + build_rep.modules_up_to_date_reused;
                if build_rep.modules_total == 0 || built_count != build_rep.modules_total {
                    anyhow::bail!(
                        "`--emit-olean` target `{}` resolved an incomplete module build ({}/{} modules materialized)",
                        target_spec,
                        built_count,
                        build_rep.modules_total
                    );
                }
                let (_, emitted_gh) =
                    crate::module_builder::read_olean_header_version_and_githash_confined(
                        &mod_spec.pkg_root,
                        &olean_path,
                    )
                    .ok_or_else(|| {
                        anyhow::anyhow!(
                            "`--emit-olean` failed to materialize confined regular `.olean` artifact at `{}`",
                            olean_path.display()
                        )
                    })?;
                let exp_gh = cfg.lean_githash.trim();
                if !exp_gh.is_empty()
                    && exp_gh != "lean-not-installed"
                    && !emitted_gh.eq_ignore_ascii_case(exp_gh)
                {
                    anyhow::bail!(
                        "`--emit-olean` emitted `.olean` githash `{}` != active compiler `{}` at `{}`",
                        emitted_gh,
                        exp_gh,
                        olean_path.display()
                    );
                }
                // The deferral's promise: the verifier reported its receipts as persisted on
                // the promise that THIS caller publishes the deferred shards, so the match
                // names every engine and has no wildcard. An engine added later fails to
                // compile here until its arm says how its deferred shards publish.
                match kernel_prov.kernel_engine {
                    crate::kernel::ResolvedKernelEngine::ConLeche
                    | crate::kernel::ResolvedKernelEngine::Both => {
                        let (lp, _ldp) =
                            crate::module_builder::try_build_lean_search_path(&cfg, false)?;
                        let search_paths: Vec<PathBuf> = std::env::split_paths(&lp)
                            .filter(|p| !p.as_os_str().is_empty())
                            .collect();
                        let ctx_label =
                            format!("`--emit-olean` module `{}`", mod_spec.module_name);
                        match crate::kernel::verify_and_run_con_leche_olean(
                            &kernel_prov,
                            &search_paths,
                            std::slice::from_ref(&mod_spec.module_name),
                            &[],
                            None,
                            None,
                            &ctx_label,
                        )? {
                            crate::kernel::ConLecheExecutionOutcome::Accepted(_) => {
                                publish_deferred(
                                    store,
                                    &toolchain,
                                    &mut deferred_shards,
                                    DeferredKey::Engine,
                                )?;
                            }
                            crate::kernel::ConLecheExecutionOutcome::FallbackToStandard {
                                downgraded,
                                ..
                            } => {
                                // Standard Lean kernel already built and verified the emitted
                                // `.olean`. Publish deferred shards ONLY under their `Standard`
                                // keys (`digest = None`), never under the declined `con-leche`
                                // key (kills M7). No other row exists under that key to undo:
                                // the deferral holds every local mint, and a remote verify,
                                // whose helper publishes on its reply, was declined for this
                                // kernel before any arm ran (`remote_for_kernel`).
                                // Those rows serve a standard-kernel check, but not a repeat
                                // of this run, whose lookup reads the con-leche keys: the
                                // summary says so (`note_con_leche_fallback_receipts`).
                                kernel_prov = downgraded;
                                kernel_prov.insert_json_fields(&mut out_json);
                                let standard_published = deferred_shards.len();
                                publish_deferred(
                                    store,
                                    &toolchain,
                                    &mut deferred_shards,
                                    DeferredKey::Standard,
                                )?;
                                note_con_leche_fallback_receipts(
                                    &mut out_json,
                                    standard_published,
                                    &file,
                                );
                            }
                        }
                    }
                    crate::kernel::ResolvedKernelEngine::Alien
                    | crate::kernel::ResolvedKernelEngine::BothAlien => {
                        let (lp, _) = crate::module_builder::try_build_lean_search_path(&cfg, false)?;
                        let search_paths: Vec<PathBuf> = std::env::split_paths(&lp).collect();
                        let verdict = verify_emitted_alien_olean(
                            &mut kernel_prov,
                            &canon_dir,
                            &search_paths,
                            &mod_spec.module_name,
                        );
                        // The verifier takes the provenance mutably. Today it writes only its
                        // `export` field, which `KernelProvenance::insert_json_fields` does
                        // not read, so the re-insert below changes nothing; it is there so
                        // the summary keeps describing the provenance the publish runs under
                        // if the verifier ever writes a field the summary carries (the
                        // ConLeche arm above re-inserts for the same reason, after its
                        // downgrade replaces the provenance whole).
                        kernel_prov.insert_json_fields(&mut out_json);
                        publish_deferred_after_alien_verdict(
                            store,
                            &toolchain,
                            &mut deferred_shards,
                            verdict,
                        )?;
                    }
                    crate::kernel::ResolvedKernelEngine::Standard => {
                        // Standard provenance carries no shard digest (`shard_cache_digest()`
                        // is `None` for it, which kernel.rs's own tests pin), and the
                        // deferral above is taken only when a digest exists, so a Standard
                        // run deferred nothing.
                        debug_assert!(
                            deferred_shards.is_empty(),
                            "a Standard run deferred shards it has no arm to publish"
                        );
                    }
                }
                // The belt behind the deferral's promise: every arm above publishes the whole
                // deferral after its verifier's `Ok`, and any other verdict has already
                // failed the check. A deferral still here was never published, so the
                // verifier's persisted claim is withdrawn: verified, no row a repeat run
                // reads, nothing to blame.
                if !deferred_shards.is_empty() {
                    eprintln!(
                        "[turbo-lean] warning: `{}` left {} deferred shard receipt(s) unpublished after its kernel verdict; reporting its receipts as not persisted",
                        file.display(),
                        deferred_shards.len()
                    );
                    note_receipts_persisted(
                        &mut out_json,
                        false,
                        ReceiptsPersistence::Partial,
                        None,
                        &file,
                    );
                }
                let total_ms = t0.elapsed().as_millis() as i64;
                if let Some(obj) = out_json.as_object_mut() {
                    obj.insert("olean_emitted".to_string(), serde_json::json!(true));
                    obj.insert(
                        "olean_path".to_string(),
                        serde_json::json!(olean_path.display().to_string()),
                    );
                    obj.insert(
                        "module_name".to_string(),
                        serde_json::json!(mod_spec.module_name),
                    );
                    obj.insert(
                        "olean_cached".to_string(),
                        serde_json::json!(
                            build_rep.modules_cached > 0 && build_rep.modules_compiled == 0
                        ),
                    );
                    if let Some(ref posture) = build_rep.transitive_csimp_posture_digest {
                        obj.insert(
                            "transitive_csimp_posture_digest".to_string(),
                            serde_json::json!(posture),
                        );
                    }
                    obj.insert("elapsed_ms".to_string(), serde_json::json!(total_ms));
                }
                phase_timer.record_span_since("emit_olean", emit_olean_started);
                if emit_stdout && !json_output {
                    println!(
                        "[turbo-lean] VERIFIED & EMITTED OLEAN {} -> {} ({} ms)",
                        file.display(),
                        olean_path.display(),
                        total_ms
                    );
                }
            }
            Ok(out_json)
        }
    })();
    let decl_with_sorry_siblings = decl_mode && split.hygiene.has_sorry;
    if res_or_err.is_err() && (allow_sorry || decl_with_sorry_siblings) {
        crate::lake_build::purge_sorry_artifacts_after_allow_sorry_failure(
            &canon_dir,
            std::slice::from_ref(&canon_resolved_initial),
        );
    }
    let mut res = res_or_err?;
    if !emit_olean {
        let recheck_started = Instant::now();
        let recheck_res = crate::lake_build::recheck_dependents_if_nonlocal_for_check(
            store,
            &canon_dir,
            &resolved_file,
            allow_sorry,
            decl_mode,
            decl_with_sorry_siblings,
            true,
        );
        if recheck_res.is_err() && (allow_sorry || decl_with_sorry_siblings) {
            crate::lake_build::purge_sorry_artifacts_after_allow_sorry_failure(
                &canon_dir,
                std::slice::from_ref(&canon_resolved_initial),
            );
        }
        recheck_res?;
        phase_timer.record_span_since("dependent_recheck", recheck_started);
    }
    debug_assert_receipts_fields(&res);
    phase_timer.attach_to_json(&mut res);
    if emit_stdout && json_output {
        println!("{}", serde_json::to_string_pretty(&res)?);
    }
    Ok(res)
}

impl TurboStore {
    #[cfg(test)]
    pub fn has_theorem_shard(&self, shard_key: &str) -> bool {
        self.has_cached_action_readonly(shard_key, "trusted")
            .unwrap_or(false)
    }
    pub fn put_theorem_shard(
        &mut self,
        toolchain: &str,
        shard_key: &str,
        decl_name: &str,
        receipt_bytes: &[u8],
        duration_ms: i64,
    ) -> Result<()> {
        let items = [(
            shard_key.to_string(),
            decl_name.to_string(),
            receipt_bytes.to_vec(),
            duration_ms.max(1),
        )];
        self.batch_publish_theorem_shards(toolchain, "trusted", &items)
    }
    pub fn batch_put_theorem_shards(
        &mut self,
        toolchain: &str,
        items: &[(String, String, Vec<u8>, i64)],
    ) -> Result<()> {
        self.batch_publish_theorem_shards(toolchain, "trusted", items)
    }
}

/// Replay `subshards` (`(step_label, receipt_key, decl_source)`) one by one over `prefix_source`,
/// minting a provenance-pinned receipt per replay; a key with a current receipt is a hit and is
/// not replayed. Returns `(hits, newly_verified)`. Receipt keys are trusted input.
#[cfg(test)]
pub fn verify_subshards_out_of_core(
    store: &mut TurboStore,
    toolchain: &str,
    lean_path: &str,
    env_vars: &HashMap<String, String>,
    lean_bin: &Path,
    prefix_source: &str,
    subshards: &[(String, String, String)],
) -> Result<(usize, usize)> {
    let governor = crate::shm_cache::MemoryBudgetGovernor::detect();
    if governor.is_low_memory_mode() {
        let shm_dir = store.fast_staging_dir();
        let disk_spill_dir = store.root.join("disk_spill");
        let _ = crate::shm_cache::spill_shm_to_disk_dir(
            &shm_dir,
            &disk_spill_dir,
            governor.recommended_shm_quota_bytes(),
        );
    }
    let prefix_env_hash = blake3::hash(prefix_source.as_bytes()).to_hex().to_string();
    let (mut disk_cached_hits, mut newly_verified) = (0usize, 0usize);
    for (step_label, sub_shard_key, sub_decl_source) in subshards {
        if store_has_provenanced_subshard(store, sub_shard_key) {
            disk_cached_hits += 1;
            continue;
        }
        let step_t0 = Instant::now();
        let reply = crate::zygote::eval_shard_via_zygote(
            store,
            toolchain,
            lean_path,
            env_vars,
            lean_bin,
            prefix_source,
            sub_decl_source,
            &[],
        )?;
        if !reply.import_ok || !reply.ok {
            anyhow::bail!(
                "Out-of-core sub-shard `{}` ({}) verification failed: {}",
                step_label,
                sub_shard_key,
                reply.errors.join("; ")
            );
        }
        let dur_ms = (step_t0.elapsed().as_millis() as i64).max(1);
        let sub_hash = blake3::hash(sub_decl_source.as_bytes())
            .to_hex()
            .to_string();
        let receipt = serde_json::to_vec(&serde_json::json!({
            "decl": step_label, "sub_shard_key": sub_shard_key, "prefix_env_hash": prefix_env_hash,
            "stmt_hash": sub_hash, "proof_hash": sub_hash, "verified_at": db::now_unix(),
            "scanner_version": crate::zygote::ZYGOTE_SCANNER_VERSION,
            "replay_version": crate::zygote::ZYGOTE_REPLAY_VERSION,
        }))?;
        store.put_theorem_shard(toolchain, sub_shard_key, step_label, &receipt, dur_ms)?;
        newly_verified += 1;
    }
    Ok((disk_cached_hits, newly_verified))
}

/// What a verified set shows; every other outcome is an `Err`.
#[allow(dead_code)]
#[derive(Debug)]
pub(crate) struct UntrustedCutsVerdict {
    pub(crate) shards_verified: usize,
    /// Shards reused from a current-provenance receipt instead of replayed.
    pub(crate) hits: usize,
    /// Kernel `statement-v1` hash of the original statement, attested with no shard in scope.
    pub(crate) original_kernel_type_hash: String,
}

/// The alien verifier's answer for an `--emit-olean` module, as the type the publishing
/// arm matches on. It guards this file's side only: a variant added here is a compile
/// error at that match. It does not see inside the verifier.
/// `crate::kernel::verify_and_run_alien_olean` returns `Ok` only after the alien verifier
/// accepted every root module, and any other outcome (a rejection, a missing exporter) is
/// an `Err`, so `Accepted` is the only variant today; [`verify_emitted_alien_olean`] maps
/// every `Ok` to it without reading the value. If that function ever reports a soft
/// downgrade inside its `Ok` (as the con-leche verifier does with `FallbackToStandard`),
/// this mapping must read it and grow a variant, or the shards would publish under the
/// alien key; nothing fails to compile on its own.
#[derive(Debug, PartialEq, Eq)]
enum AlienEmitOutcome {
    Accepted,
}

fn verify_emitted_alien_olean(
    kernel_prov: &mut crate::kernel::KernelProvenance,
    canon_dir: &Path,
    search_paths: &[PathBuf],
    module_name: &str,
) -> Result<AlienEmitOutcome> {
    crate::kernel::verify_and_run_alien_olean(
        kernel_prov,
        Some(canon_dir),
        search_paths,
        &[module_name.to_string()],
        None,
        &format!("`--emit-olean` module `{module_name}`"),
    )?;
    Ok(AlienEmitOutcome::Accepted)
}

/// Which of its two keys a deferred shard publishes under once the emitted module's
/// verifier answered: the key of the engine that verified it (`engine_key`, computed with
/// that engine's digest), or the `Standard` key (`standard_key`, no digest) when the
/// engine declined and the standard kernel's verdict stands.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum DeferredKey {
    Engine,
    Standard,
}

/// The one publish of an `--emit-olean` run's deferred shards, which every engine arm calls
/// after its verifier's `Ok`: it takes the whole deferral and publishes it under `key`, so
/// no arm can publish part of it, and nothing is left for the caller's belt to find.
fn publish_deferred(
    store: &mut TurboStore,
    toolchain: &str,
    deferred_shards: &mut Vec<single_file::DeferredShardPublish>,
    key: DeferredKey,
) -> Result<()> {
    if deferred_shards.is_empty() {
        return Ok(());
    }
    let batch_items: Vec<(String, String, Vec<u8>, i64)> = std::mem::take(deferred_shards)
        .into_iter()
        .map(|d| {
            let shard_key = match key {
                DeferredKey::Engine => d.engine_key,
                DeferredKey::Standard => d.standard_key,
            };
            (shard_key, d.decl_name, d.receipt, d.dur_ms)
        })
        .collect();
    store.batch_publish_theorem_shards(toolchain, "trusted", &batch_items)
}

/// The alien arm's publish of the deferred shards: under an alien engine their keys were
/// computed with the alien engine digest (`engine_key` holds whichever engine digest keyed
/// the run), so they publish under the engine key, and only on an `Accepted` verdict. A
/// verdict that is an `Err` returns before any publish, so a module the alien verifier did
/// not accept leaves no row under the alien engine key, and the error fails the check.
fn publish_deferred_after_alien_verdict(
    store: &mut TurboStore,
    toolchain: &str,
    deferred_shards: &mut Vec<single_file::DeferredShardPublish>,
    verdict: Result<AlienEmitOutcome>,
) -> Result<()> {
    match verdict? {
        AlienEmitOutcome::Accepted => {
            publish_deferred(store, toolchain, deferred_shards, DeferredKey::Engine)
        }
    }
}

/// What a run did about persisting receipts, beside the bool the JSON has always carried
/// (`receipts_persistence`). The states partition on the PERSIST GATE, and the bool reads
/// true only when the next run of the same input finds every verify it made:
/// - `Stored`: the arm's publishes ran for everything the run owed the store.
/// - `NotDue`: no publish was due. Two shapes share it: nothing to store (every shard
///   hit), which reads true, and receipts this arm never stores by design (modulo-sorry
///   replays, a kernel-gate deferral, the kernel-audit arm, a whole-file verify of a shard
///   its lookup has no kernel type hash for), which reads false: the
///   pairing (false, "not_due") is the machine-readable policy-gated signature, which
///   directory mode counts apart from degrade skips. A directory reads it the same way:
///   any policy-gated file in it makes the directory (false, "not_due").
/// - `SkippedDegraded`: receipts that were otherwise due were skipped because the split
///   was degraded. Always carries the reason tag.
/// - `Partial`: some verified shards were left with no row under a key the next run's own
///   lookup reads, with no degrade to blame. The shapes: a keyed remote file arm whose
///   reply did not attest every item (the offload helper mints a row only for an attested
///   item; the arm reads its rows back to know); a directory's remote cross-file verify
///   whose read-back of its client-attested rows finds shards the directory's lookup
///   would not serve (an item sent with no expected kernel type, because its file's
///   identity confirmation failed or the file is not eligible for sharding; a read that
///   failed; or any item of an `--allow-sorry` run, whose lookup does not serve the
///   attested form, so such a run always reads `partial`; `remote_unmirrored` names the
///   count); a sharded modulo-sorry run with a verify the strict check never finished
///   (`uncertified_verified`); an `--emit-olean` run whose
///   con-leche verifier declined the module, so its deferred shards were stored under the
///   standard kernel's keys, which a repeat `--emit-olean` run under con-leche does not
///   read (they still serve a standard-kernel check); an `--emit-olean` deferral still
///   unpublished after the engine match (a belt no arm reaches today); a gate-expected
///   store whose publish left no row the lookup serves (`receipts_outcome_after_publish`;
///   the parallel and sharded modulo-sorry publish helpers fold a receipt minted with no
///   kernel type hash into it, a belt no input reaches today); and one
///   release-only fallback for a sub-run that broke its contract (a directory sub-run
///   summary the fold could not read). Always reads false.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum ReceiptsPersistence {
    Stored,
    NotDue,
    SkippedDegraded,
    Partial,
}

impl ReceiptsPersistence {
    fn as_str(self) -> &'static str {
        match self {
            Self::Stored => "stored",
            Self::NotDue => "not_due",
            Self::SkippedDegraded => "skipped_degraded",
            Self::Partial => "partial",
        }
    }
}

/// The summary's truth about PERSISTENCE, shared by every check arm that prints one:
/// `persisted` is the SAME condition that guarded the arm's publishes, so the JSON can
/// never claim a store that did not happen. `state` refines the false cases: a degrade
/// skip names its reason on stderr and in the JSON (`degrade_reason`), naming the
/// subject; a policy-gated run (receipts this arm never stores) stays silent on stderr —
/// the resolve-time warning already named any degrade once per project and cause.
/// Returns the flag so each arm's human line can say which. The legal pairings are
/// (true, stored), (true, not_due), (false, not_due), (false, skipped_degraded) and
/// (false, partial), and the reason rides exactly the skipped state. (Children of `check`
/// see this without a `pub`.)
fn note_receipts_persisted(
    out_json: &mut serde_json::Value,
    persisted: bool,
    state: ReceiptsPersistence,
    degrade_reason: Option<&str>,
    subject: &Path,
) -> bool {
    debug_assert!(
        matches!(
            (persisted, state),
            (true, ReceiptsPersistence::Stored)
                | (true, ReceiptsPersistence::NotDue)
                | (false, ReceiptsPersistence::NotDue)
                | (false, ReceiptsPersistence::SkippedDegraded)
                | (false, ReceiptsPersistence::Partial)
        ),
        "illegal receipts pairing: persisted={persisted}, state={state:?}"
    );
    debug_assert_eq!(
        state == ReceiptsPersistence::SkippedDegraded,
        degrade_reason.is_some(),
        "the degrade reason rides exactly the skipped_degraded state"
    );
    out_json["receipts_persisted"] = serde_json::Value::Bool(persisted);
    out_json["receipts_persistence"] = serde_json::Value::String(state.as_str().to_string());
    if state == ReceiptsPersistence::SkippedDegraded {
        if let Some(reason) = degrade_reason {
            out_json["degrade_reason"] = serde_json::Value::String(reason.to_string());
            eprintln!(
                "[turbo-lean] warning: receipts for `{}` were NOT persisted (the olean search dirs did not resolve: {reason}); the next run re-verifies it",
                subject.display()
            );
        }
    } else if let Some(obj) = out_json.as_object_mut() {
        // A summary noted a second time with another state drops a reason an earlier note
        // left, so the reason never sits beside a state other than the skipped one.
        obj.remove("degrade_reason");
    }
    persisted
}

/// The receipts truth after a con-leche decline published an `--emit-olean` run's
/// deferred shards under their standard keys: those rows serve a standard-kernel check,
/// but a repeat `--emit-olean` run resolves con-leche again and looks its shards up under
/// the con-leche keys only, so it finds none of them and verifies them again. When the
/// fallback published any shard (`standard_published`), the summary is re-noted as
/// (false, partial) with one stderr line naming `subject`. A summary already reading a
/// degrade skip keeps it (the skip outranks a shortfall), and a fallback that published
/// nothing changes nothing.
fn note_con_leche_fallback_receipts(
    out_json: &mut serde_json::Value,
    standard_published: usize,
    subject: &Path,
) {
    if standard_published == 0
        || out_json["receipts_persistence"]
            == ReceiptsPersistence::SkippedDegraded.as_str()
    {
        return;
    }
    eprintln!(
        "[turbo-lean] warning: the con-leche kernel declined `{}`, so its {} verified shard receipt(s) were stored under the standard kernel's keys, which a repeat `--emit-olean` run under con-leche does not read; reporting its receipts as not persisted",
        subject.display(),
        standard_published
    );
    note_receipts_persisted(out_json, false, ReceiptsPersistence::Partial, None, subject);
}

/// The owed-first rule every gate-keyed arm reports by, over the two classes a run's
/// verifies (of shards that lacked a receipt) fall into: `storable_owed`, a verify the arm
/// stores a receipt for on a healthy env, and `policy_owed`, a verify it never stores on
/// any env (a modulo-sorry replay, a decl in a file that is not clean for certification,
/// a kernel-gate deferral, an audit-only arm). Nothing owed reads true whatever the env
/// (a skip of a publish that was never due blames nothing). A degrade blames only the
/// storable class, so it decides the state whenever a storable verify was skipped. A
/// policy verify otherwise reads (false, not_due): the next run verifies it again, and
/// on a healthy env too.
fn receipts_outcome_by_class(
    storable_owed: bool,
    policy_owed: bool,
    degraded: bool,
) -> (bool, ReceiptsPersistence) {
    if storable_owed && degraded {
        (false, ReceiptsPersistence::SkippedDegraded)
    } else if policy_owed {
        (false, ReceiptsPersistence::NotDue)
    } else if storable_owed {
        (true, ReceiptsPersistence::Stored)
    } else {
        (true, ReceiptsPersistence::NotDue)
    }
}

/// [`receipts_outcome_by_class`] with a third class, `uncertified_owed`: a verify that
/// passed only the modulo-sorry check, with no sorry used, because the strict check never
/// reached a verdict (it crashed, timed out or failed its import). It is never stored, and
/// it is neither a policy (nothing in the shard needs a sorry) nor a degrade, so it reads
/// `partial`: verified, with no row a repeat run reads and nothing to blame. A degrade that
/// skipped a storable verify still decides first, as the directory note's order has it.
fn receipts_outcome_by_classes(
    storable_owed: bool,
    uncertified_owed: bool,
    policy_owed: bool,
    degraded: bool,
) -> (bool, ReceiptsPersistence) {
    if storable_owed && degraded {
        (false, ReceiptsPersistence::SkippedDegraded)
    } else if uncertified_owed {
        (false, ReceiptsPersistence::Partial)
    } else {
        receipts_outcome_by_class(storable_owed, policy_owed, degraded)
    }
}

/// [`receipts_outcome_by_class`] for an arm whose verifies all share one class: `owed`
/// (it verified anything that lacked a receipt) and `policy_stores` (it stores receipts of
/// this kind at all).
fn receipts_outcome(
    owed: bool,
    policy_stores: bool,
    degraded: bool,
) -> (bool, ReceiptsPersistence) {
    receipts_outcome_by_class(owed && policy_stores, owed && !policy_stores, degraded)
}

/// [`receipts_outcome`] for an arm that knows whether its publishes left the next run a
/// row to serve. `left_unpublished` is set when a verify the gate expected to store left
/// no row the next run's lookup serves: no lease was granted for its key, the lease-backed
/// write wrote nothing, the row it wrote fails the lookup's own test
/// (`rows_lookup_would_not_serve`), or the receipt was minted for a key the lookup has no
/// kernel type hash for. That turns a gate's `stored` into `partial`; every other state
/// stands, since it already claims no store. The first two causes are belts (only a
/// degrade-marked key goes without a lease, only a marked lease writes nothing, and both
/// lease-publishing arms skip their publishes on a degrade). The third is a belt in the
/// whole-file arm, which publishes only the shards its lookup has a kernel type hash for
/// (`single_file::whole_file_receipts_outcome` classes the others as policy) and reads back
/// a row a concurrent run left under a hash the lookup does not expect. The fourth is the
/// parallel and sharded modulo-sorry arms' fold over their mints
/// (`single_file::publish_parallel_verified`, `single_file::publish_sharded_clean_receipts`),
/// a belt no input reaches today: both arms run only once every shard key has its hash.
fn receipts_outcome_after_publish(
    owed: bool,
    policy_stores: bool,
    degraded: bool,
    left_unpublished: bool,
) -> (bool, ReceiptsPersistence) {
    match receipts_outcome(owed, policy_stores, degraded) {
        (true, ReceiptsPersistence::Stored) if left_unpublished => (false, ReceiptsPersistence::Partial),
        outcome => outcome,
    }
}

/// [`note_receipts_persisted`] for an outcome one of the rules above computed: the reason
/// (with the unknown-tag belt, so a marked state always names one) rides only the skipped
/// state.
fn note_receipts_state(
    out_json: &mut serde_json::Value,
    (persisted, state): (bool, ReceiptsPersistence),
    degrade_reason: Option<&str>,
    subject: &Path,
) -> bool {
    let reason = (state == ReceiptsPersistence::SkippedDegraded)
        .then(|| degrade_reason.unwrap_or(crate::lake_build::UNKNOWN_DEGRADE_REASON));
    note_receipts_persisted(out_json, persisted, state, reason, subject)
}

/// [`note_receipts_state`] driven by [`receipts_outcome`]: the arm passes the facts its
/// gate read.
fn note_receipts_outcome(
    out_json: &mut serde_json::Value,
    owed: bool,
    policy_stores: bool,
    degraded: bool,
    degrade_reason: Option<&str>,
    subject: &Path,
) -> bool {
    note_receipts_state(
        out_json,
        receipts_outcome(owed, policy_stores, degraded),
        degrade_reason,
        subject,
    )
}

/// Whether a remote verify may stand for this run's kernel: only the standard kernel. A
/// remote request names no kernel, so the remote verifies under its own configuration,
/// while every arm keys its receipts with the run's kernel digest
/// (`KernelProvenance::shard_cache_digest`), and the offload helper publishes its local
/// rows under those keys on the reply. The match names every engine, so an engine added
/// later fails to compile here until it says whether a remote serves it.
///
/// What declining closes, and what it only contains. CLOSURE: an `--emit-olean` run under
/// another kernel defers its local mints until that kernel's verdict on the emitted module,
/// and a remote verify would have published before it, rows no fallback verdict can take
/// back. CONTAINMENT: a plain run under another kernel never runs that kernel in `check` at
/// all (its engine runs only in the `--emit-olean` verdict); its local arms verify on the
/// standard Lean kernel and publish under the engine-digest keys just as a remote verify
/// would. The decline does not make such a run sound; it keeps those rows out of the
/// remote's shared store, which keys them as this client sent them and serves them to
/// every client on that kernel.
fn remote_serves_kernel(kernel_prov: &crate::kernel::KernelProvenance) -> bool {
    use crate::kernel::ResolvedKernelEngine as E;
    match kernel_prov.kernel_engine {
        E::Standard => true,
        E::ConLeche | E::Both | E::Alien | E::BothAlien => false,
    }
}

/// The run's one kernel decision about its remote, made once right after the kernel
/// resolves and before any arm runs: under a kernel a remote verify cannot stand for
/// ([`remote_serves_kernel`]) the remote is dropped, with one stderr line, so every arm
/// downstream, the directory's sub-runs included, sees no remote configured and takes its
/// local route (build shortcut, fast paths, warm) by construction.
fn remote_for_kernel(
    remote_http: Option<String>,
    kernel_prov: &crate::kernel::KernelProvenance,
    subject: &Path,
) -> Option<String> {
    if remote_http.is_some() && !remote_serves_kernel(kernel_prov) {
        note_remote_declined_for_kernel(subject, kernel_prov.kernel_engine);
        return None;
    }
    remote_http
}

/// What a remote-configured arm does with its request, decided at its entrance from the
/// arm's one degrade binding; the directory arm adds its search-path check after it. The
/// kernel was decided once before any arm ran ([`remote_for_kernel`]).
#[derive(Debug, PartialEq, Eq)]
enum RemoteEntrance<'a> {
    NotConfigured,
    Send(&'a str),
    DeclinedForDegrade,
}

fn remote_entrance(remote_http: Option<&str>, degraded: bool) -> RemoteEntrance<'_> {
    match remote_http {
        None => RemoteEntrance::NotConfigured,
        Some(_) if degraded => RemoteEntrance::DeclinedForDegrade,
        Some(url) => RemoteEntrance::Send(url),
    }
}

impl<'a> RemoteEntrance<'a> {
    /// Print the decline line, if any, and give the remote to send to, if any.
    fn announce(self, subject: &Path, degrade_reason: Option<&str>) -> Option<&'a str> {
        match self {
            RemoteEntrance::NotConfigured => None,
            RemoteEntrance::Send(url) => Some(url),
            RemoteEntrance::DeclinedForDegrade => {
                note_remote_declined_for_degrade(subject, degrade_reason);
                None
            }
        }
    }
}

/// The one stderr line a run prints when its kernel is one a remote verify cannot stand
/// for ([`remote_for_kernel`]).
fn note_remote_declined_for_kernel(subject: &Path, engine: crate::kernel::ResolvedKernelEngine) {
    eprintln!(
        "[turbo-lean] warning: remote check declined for `{}`: a remote request names no kernel, so it cannot verify for this run's `{}` kernel; it verifies locally",
        subject.display(),
        engine
    );
}

/// The one stderr line a remote-configured arm prints when a degraded split keeps it
/// local. Marked keys never go on the wire: the server's store refuses them as the local
/// one does, so a remote verify could seed no shared cache, and the arm verifies here
/// instead. The receipts note that follows names the same reason for the skipped
/// publishes.
fn note_remote_declined_for_degrade(subject: &Path, degrade_reason: Option<&str>) {
    eprintln!(
        "[turbo-lean] warning: remote check declined for `{}`: its keys carry the degrade marker (the olean search dirs did not resolve: {}), so it verifies locally",
        subject.display(),
        degrade_reason.unwrap_or(crate::lake_build::UNKNOWN_DEGRADE_REASON)
    );
}

/// The one stderr line a remote-configured arm prints when the remote request's search
/// path does not resolve (the resolver's sentinel answer) and the arm verifies locally
/// instead. The resolver's own warning names the cause; this line says the remote was
/// skipped, which the summary shows only through its `mode`. The local arms' post-verify
/// warm of the local zygote daemon runs as for any local run: it is gated on whether the
/// request went out, not on whether a remote is configured.
fn note_remote_declined_for_search_path(subject: &Path) {
    eprintln!(
        "[turbo-lean] warning: remote check declined for `{}`: the remote request's search path did not resolve (see the warning above), so it verifies locally",
        subject.display()
    );
}

/// The one stderr line a remote-configured arm prints when its request went out but left
/// no verdict to use (the request failed, or the reply was not `ok`), so the arm verifies
/// locally instead. Without it the fallback would show only in the summary's `mode`.
fn note_remote_verify_fell_back(subject: &Path, cause: &str) {
    eprintln!("{}", remote_verify_fell_back_line(subject, cause));
}

/// The most a fall-back line quotes of its cause, in bytes: enough to name the cause.
const FELL_BACK_CAUSE_MAX_BYTES: usize = 240;

/// The fall-back line itself. It quotes only the first non-empty line of `cause`, cut to
/// `FELL_BACK_CAUSE_MAX_BYTES` on a char boundary, and names no cause when there is none, so
/// it stays one line whatever the cause holds. A failed remote batch's stderr is Lean's whole
/// output for the coalesced source, and the local verify that follows prints its own errors.
fn remote_verify_fell_back_line(subject: &Path, cause: &str) -> String {
    match first_cause_line(cause) {
        Some(cause) => format!(
            "[turbo-lean] warning: remote check for `{}` left no verdict to use ({}), so it verifies locally",
            subject.display(),
            diagnostics::truncate_at_char_boundary(cause, FELL_BACK_CAUSE_MAX_BYTES)
        ),
        None => format!(
            "[turbo-lean] warning: remote check for `{}` left no verdict to use, so it verifies locally",
            subject.display()
        ),
    }
}

/// The first non-empty line of `text`, trimmed.
fn first_cause_line(text: &str) -> Option<&str> {
    text.lines().map(str::trim).find(|l| !l.is_empty())
}

/// The cause a fall-back line gives for a reply that was not `ok`: the reply's error when it
/// says anything, else the first line of its stderr, else no detail.
fn not_ok_reply_cause(error: Option<&str>, stderr: &str) -> String {
    let why = error
        .and_then(first_cause_line)
        .or_else(|| first_cause_line(stderr));
    match why {
        Some(why) => format!("the reply was not ok: {why}"),
        None => "the reply was not ok".to_string(),
    }
}

/// True when any wire item's key carries the degrade marker: the one read both the
/// publish gate and the summary of a KEYED remote arm use, since the keys are what the
/// local batch entrance and the server's store gate on.
fn wire_items_degraded(items: &[crate::pack::CheckShardBatchItem]) -> bool {
    items
        .iter()
        .any(|i| crate::lake_build::key_carries_degrade(&i.shard_key))
}

/// The persistence note of a KEYED remote arm: the degrade half reads the same wire keys
/// its publish gate reads ([`wire_items_degraded`]), never the split flag, and the stored
/// half reads what actually landed: `unstored` is the arm's read-back count of items the
/// single-file lookup would not serve under either form it reads
/// ([`items_lookup_would_not_serve`]),
/// so a reply that did not attest every item, a stale row the lookup would invalidate, or
/// a read-back that failed, reads `partial`, never `stored`.
fn note_wire_receipts_persisted(
    out_json: &mut serde_json::Value,
    items: &[crate::pack::CheckShardBatchItem],
    unstored: usize,
    subject: &Path,
) -> bool {
    let degraded = wire_items_degraded(items);
    let reason = degraded.then(|| {
        items
            .iter()
            .find_map(|i| crate::lake_build::degrade_reason_in(&i.shard_key))
            .unwrap_or(crate::lake_build::UNKNOWN_DEGRADE_REASON)
    });
    let (persisted, state) = if degraded {
        (false, ReceiptsPersistence::SkippedDegraded)
    } else if unstored > 0 {
        (false, ReceiptsPersistence::Partial)
    } else {
        (true, ReceiptsPersistence::Stored)
    };
    note_receipts_persisted(out_json, persisted, state, reason, subject)
}

/// How many of the wire `items` a repeat single-file check would NOT serve as a hit, read
/// back from the store after a publish: the truth a summary reports, rather than a
/// prediction of what the store's entrance filter or its upsert rule admitted. The keyed
/// remote arms whose rows a single-file re-check serves both call it, and so does the
/// directory's remote cross-file arm, whose lookup serves the same rows under the same
/// test; each pairs every request item with the shard's own `decl_name()`, the name the
/// lookup passes. The two remote `--decl` arms call it too (`remote_decl_receipts_outcome`),
/// with the attested form not served, since the plain key is the only row they write.
///
/// It applies the lookup's own test, not row presence, through the same store call the
/// lookup makes (`try_has_attested_decl_receipt`, the error-keeping form of
/// `has_attested_decl_receipt`): an item counts as stored only when the plain key, or its
/// `client-attested-v1:` form where the lookup reads that form at all
/// (`attested_form_served`, which the single-file lookup grants only to a strictly clean
/// file checked without `--allow-sorry`), holds a trusted, completed, intact row whose
/// receipt names the shard's decl and its expected kernel type hash under current verifier
/// versions. A row that fails that test is one the lookup invalidates and re-verifies, so
/// it was never a stored receipt. A trusted publish replaces the row it lands on (the upsert
/// updates the action and swaps its outputs), but a row this run did not write keeps
/// whatever receipt it had: a plain key the offload helper never writes, or an attested key
/// whose item the reply did not attest. An item with no expected kernel type hash can never
/// pass the lookup, so it counts as missing. The callers run only on strictly clean files,
/// where the lookup's gate on the plain form is open.
///
/// The read-back only fills in the summary, and the verdict already stands, so a failed
/// read (a busy shared store, say) does not fail the check: it warns once, naming
/// `subject`, and counts each item it could not read as missing, which reports the
/// receipts as not persisted. Under-claiming is the safe direction for a receipt report.
fn items_lookup_would_not_serve(
    store: &TurboStore,
    items: &[(&crate::pack::CheckShardBatchItem, &str)],
    attested_form_served: bool,
    subject: &Path,
) -> usize {
    let rows: Vec<(&str, &str, Option<&str>)> = items
        .iter()
        .map(|(item, decl)| {
            (item.shard_key.as_str(), *decl, item.expected_kernel_type_hash.as_deref())
        })
        .collect();
    rows_lookup_would_not_serve(store, &rows, attested_form_served, subject)
}

/// [`items_lookup_would_not_serve`] over plain rows, for an arm that publishes under keys it
/// derived itself: each row is a key, the decl the lookup passes, and the kernel type hash
/// the lookup expects for it. `None` means the lookup has no hash to pass, so it can never
/// serve the row, and the row counts as missing whatever landed under its key.
fn rows_lookup_would_not_serve(
    store: &TurboStore,
    rows: &[(&str, &str, Option<&str>)],
    attested_form_served: bool,
    subject: &Path,
) -> usize {
    let mut first_err: Option<anyhow::Error> = None;
    let mut missing = 0usize;
    for (shard_key, decl, kth) in rows {
        let Some(kth) = kth else {
            missing += 1;
            continue;
        };
        let serves =
            |key: &str| store.try_has_attested_decl_receipt(key, "trusted", decl, kth);
        let attested_key = crate::pack::client_attested_receipt_key(shard_key);
        let served = serves(shard_key).and_then(|plain| {
            Ok(plain || (attested_form_served && serves(&attested_key)?))
        });
        match served {
            Ok(true) => {}
            Ok(false) => missing += 1,
            Err(e) => {
                missing += 1;
                first_err.get_or_insert(e);
            }
        }
    }
    if let Some(e) = first_err {
        eprintln!(
            "[turbo-lean] warning: could not read back the receipts of `{}` ({e:#}); reporting them as not persisted",
            subject.display()
        );
    }
    missing
}

/// The drift belt beside an arm's ONE degrade binding: the split flag and the marker on
/// the keys the arm derived must agree. They agree today only because
/// `compute_shard_key_with_args` re-prepends the marker the split put on each
/// `prefix_env_hash`; a precomputed split riding beside a fresh dep list is the drift
/// case `split_row_degraded` names.
fn debug_assert_split_keys_agree<'a>(degraded: bool, keys: impl IntoIterator<Item = &'a str>) {
    if cfg!(debug_assertions) {
        for key in keys {
            debug_assert_eq!(
                degraded,
                crate::lake_build::key_carries_degrade(key),
                "split flag and key marker diverged on `{key}`"
            );
        }
    }
}

/// An arm's ONE degrade binding, failing closed: the split flag OR a marker on any key the
/// arm derived. Debug builds pin the two to agree (the belt above); a release build where
/// they drifted reads degraded, so its publish gates and its summary name the same
/// condition the store's entrance refuses, never a store it skipped.
fn split_keys_degraded<'a, I>(split_degraded: bool, keys: I) -> bool
where
    I: IntoIterator<Item = &'a str>,
    I::IntoIter: Clone,
{
    let keys = keys.into_iter();
    debug_assert_split_keys_agree(split_degraded, keys.clone());
    split_degraded || keys.into_iter().any(crate::lake_build::key_carries_degrade)
}

/// The degrade reason a split carries on its marked shards (the split writes
/// `<PREFIX>:<reason>:<hex>` onto each), for the summary helper above: the reason the split
/// recorded at fold time, and for an old row that carried only the flag, the reason off the
/// shards' marked keys (the store-enforced carrier) through
/// [`crate::lake_build::degrade_reason_in`], the one marker reader. For a split this binary
/// built the two agree, since the split marks its shards with the reason it records.
fn split_degrade_reason(split: &splitter::SplitResult) -> Option<&str> {
    split.deps_degrade_reason().or_else(|| {
        split
            .shards
            .iter()
            .find_map(|s| crate::lake_build::degrade_reason_in(&s.prefix_env_hash))
    })
}

/// ONE derivation of a remote check request's `LEAN_PATH`, shared by the file arm and
/// the `--decl` arm so the two requests cannot drift: the project's own disk when a lib
/// dir exists (no env-cache row is read, so the returned hit flag is `false`, one meaning
/// on both branches: "a checked cache row contributed to a resolve that succeeded"),
/// else the checked store-backed read with the shared error policy
/// (`remote_lean_path_from_store`: a row that fails to parse heals to None there, so an
/// `Err` is a real store failure and propagates).
///
/// The disk branch serves the same entries the store branch would, minus three kinds the
/// row adds: declared dirs that do not exist yet (no `.olean` to serve), the client
/// toolchain's own `lib/lean` (the server resolves and runs its own toolchain), and a stale
/// row's dirs the disk no longer has. Path dependencies are not among them: the project
/// lib-dir collector reads the Lake manifest's packages wherever they live.
///
/// `None` is the resolver's in-band failure answer (the search-path sentinel), never a
/// search path: the caller verifies locally, as the stateless fast path does, instead of
/// sending a request the server would refuse, and prints
/// [`note_remote_declined_for_search_path`] so the skipped remote is visible. Callers derive
/// the path only once a remote request is certain (after any local hit), so a warm hit
/// never pays the resolve or its store read.
fn remote_request_lean_path(
    store: &TurboStore,
    canon_dir: &Path,
    db_warm_on_open: bool,
) -> Result<Option<(bool, String)>> {
    #[cfg(test)]
    {
        REMOTE_LEAN_PATH_ENTRIES_FOR_TESTS.with(|n| n.set(n.get() + 1));
        if REMOTE_LEAN_PATH_FAILS_FOR_TESTS.with(|f| f.get()) {
            anyhow::bail!("planted failure of the remote search-path read");
        }
    }
    let fast_lib_lean = canon_dir.join(".lake/build/lib/lean");
    let has_pkg_lib_dir = canon_dir.join(".lake/packages").is_dir();
    let (hit, path) = if fast_lib_lean.exists() || has_pkg_lib_dir {
        (false, crate::lake_build::resolve_remote_lean_path(canon_dir, None))
    } else {
        crate::lake_build::remote_lean_path_from_store(store, canon_dir, db_warm_on_open)?
    };
    Ok((!crate::module_builder::is_invalid_lean_path(&path)).then_some((hit, path)))
}

// Test-only probes of `remote_request_lean_path`, per thread: how many times it was entered,
// and a switch that makes it fail as a store error would, so a test can show which paths
// reach it.
#[cfg(test)]
thread_local! {
    static REMOTE_LEAN_PATH_ENTRIES_FOR_TESTS: std::cell::Cell<usize> =
        const { std::cell::Cell::new(0) };
    static REMOTE_LEAN_PATH_FAILS_FOR_TESTS: std::cell::Cell<bool> =
        const { std::cell::Cell::new(false) };
}

/// Resets the entry count and sets the failure switch for the current thread, and clears
/// the switch on drop, so a failing assert cannot leave it set for a later step.
#[cfg(test)]
struct RemoteLeanPathProbe;

#[cfg(test)]
impl RemoteLeanPathProbe {
    fn new(fails: bool) -> Self {
        REMOTE_LEAN_PATH_FAILS_FOR_TESTS.with(|f| f.set(fails));
        REMOTE_LEAN_PATH_ENTRIES_FOR_TESTS.with(|n| n.set(0));
        Self
    }

    fn entries(&self) -> usize {
        REMOTE_LEAN_PATH_ENTRIES_FOR_TESTS.with(|n| n.get())
    }
}

#[cfg(test)]
impl Drop for RemoteLeanPathProbe {
    fn drop(&mut self) {
        REMOTE_LEAN_PATH_FAILS_FOR_TESTS.with(|f| f.set(false));
    }
}

/// The arm-coverage rule, made permanent at the one egress every check summary passes:
/// a summary without its persistence fields is an arm that broke the rule, and every
/// test that exercises it fails here.
fn debug_assert_receipts_fields(res: &serde_json::Value) {
    debug_assert!(
        res.get("receipts_persisted").is_some() && res.get("receipts_persistence").is_some(),
        "a check arm emitted a summary without its persistence fields"
    );
}

/// Receipt key of one element of an untrusted set, derived from what its replay depended on: the
/// toolchain, the text it replayed over (`env_source`), the digests of the modules that text
/// imports (`imports`, as the check path feeds the splitter) and the element itself. The `trusted`
/// receipt table is one flat key space and a current receipt skips the replay, so a key the planner
/// chose could alias another consumer's receipt, and one blind to the imports would hit after an
/// imported module changed. The replays pass no Lean options, so that component stays empty. The
/// `v5` prefix excludes both pre-sandbox receipts and experimental v4 receipts
/// produced without the effects gate.
pub(crate) fn untrusted_cut_store_key(
    toolchain: &str,
    imports: &[String],
    env_source: &str,
    label: &str,
    source: &str,
) -> String {
    let hash = |text: &str| blake3::hash(text.as_bytes()).to_hex().to_string();
    let fission = single_decl::compute_fission_store_key_with_args;
    let env = format!("{}:{}", hash(&imports.join("\n")), hash(env_source));
    let step = format!("{label}:{}", hash(source));
    let key = fission(toolchain, &env, &step, &[]);
    let base = format!("untrusted-cuts-v5:{key}");
    // The import-digest hash above would destroy the degraded marker the digests carry;
    // re-prepend it, with the list's own reason tag (`key_carries_degrade`'s doc), read by
    // the same list fold the splitter records its reason with.
    if let Some(reason) = crate::lake_build::list_degrade_reason(imports) {
        return format!(
            "{}:{reason}:{base}",
            crate::lake_build::INVALID_SEARCH_DIRS_PREFIX
        );
    }
    base
}

/// Replay `items` (`(step_label, receipt_key, decl_source)`) one by one over `env_source` with no
/// `sorry` stub exempt: `allow_stub` is off, so a `… := sorry` in `env_source` is never admitted as
/// a checkpoint, and every declaration of the item must report its real transitive axioms
/// (`Lean.collectAxioms`) with none outside `{propext, Quot.sound, Classical.choice}`. A cut that
/// reaches `sorryAx` through a prefix lemma (`theorem premise : False := sorry`) is rejected, where
/// `verify_subshards_out_of_core` would accept it modulo the prefix stubs. Mints a receipt per
/// replay; a key with a current receipt is a hit. With `pinned` (`(declaration, kernel type hash)`)
/// each replay's own reply must also elaborate that declaration to that hash, the receipt records
/// the hash, and only a receipt that carries it is a hit. Returns `(hits, newly_verified)`.
///
/// The text is untrusted, so each replay runs in a worker under `bwrap` (`sandbox`), never in the
/// shared pool: elaboration can run code, and the worker is all that stands between it and the host.
///
/// A key carrying the degrade marker verifies without storing its receipt: the key was
/// built over a DEGRADED import-hash list, whose per-call belt entry no later run can
/// re-derive, so the receipt would never be read back (and the hit probe never fires for
/// one). The skip reads the marker off the key (`key_carries_degrade`), the same bytes
/// the store's gates read.
#[allow(clippy::too_many_arguments)]
fn replay_untrusted_cuts_audited(
    store: &mut TurboStore,
    toolchain: &str,
    lean_path: &str,
    env_vars: &HashMap<String, String>,
    lean_bin: &Path,
    sandbox: &crate::zygote::UntrustedSandboxSpec,
    env_source: &str,
    items: &[(String, String, String)],
    pinned: Option<&(String, String)>,
) -> Result<(usize, usize)> {
    let env_hash = blake3::hash(env_source.as_bytes()).to_hex().to_string();
    let namespace = splitter::open_namespace_prefix(env_source);
    let (mut hits, mut verified) = (0usize, 0usize);
    for (label, key, source) in items {
        let hit = pinned.map_or_else(
            || store_has_provenanced_subshard(store, key),
            |(_, hash)| store.has_attested_decl_receipt(key, "trusted", label, hash),
        );
        if hit {
            hits += 1;
            continue;
        }
        let scoped = format!("{namespace}{source}");
        let targets: Vec<String> = split_lean_source(&scoped, &[])
            .shards
            .iter()
            .map(|shard| shard.rooted_name())
            .collect();
        anyhow::ensure!(!targets.is_empty(), "`{label}` declares nothing to audit");
        let combined = if env_source.trim().is_empty() {
            format!("{}\n", source.trim_end())
        } else {
            format!("{}\n\n{}\n", env_source.trim_end(), source.trim_start())
        };
        let started = Instant::now();
        let reply = crate::zygote::eval_with_zygote_pool_for_target_axiom_audit(
            store,
            toolchain,
            lean_path,
            env_vars,
            lean_bin,
            &combined,
            &targets,
            None,
            &[],
            Some(sandbox),
        )?;
        anyhow::ensure!(
            reply.import_ok && reply.ok && !reply.crashed && !reply.timed_out,
            "`{label}` ({key}) failed kernel replay: {}",
            reply.errors.join("; ")
        );
        let expected = pinned.map(std::slice::from_ref).unwrap_or_default();
        crate::zygote::verify_attested_decl_types(&reply.decl_types, expected)?;
        let axioms = reply.target_axioms.as_deref().with_context(|| {
            format!("`{label}`: the worker reported no transitive axioms (fail-closed)")
        })?;
        let audit = crate::mcp::audit_target_axioms(axioms);
        anyhow::ensure!(
            !audit.has_disallowed(),
            "`{label}` transitively depends on disallowed axioms {:?} (sorryAx: {})",
            audit.disallowed_axioms,
            audit.sorry_ax
        );
        let dur_ms = (started.elapsed().as_millis() as i64).max(1);
        let source_hash = blake3::hash(source.as_bytes()).to_hex().to_string();
        let mut receipt = serde_json::json!({
            "decl": label, "sub_shard_key": key, "prefix_env_hash": env_hash,
            "stmt_hash": source_hash, "proof_hash": source_hash, "verified_at": db::now_unix(),
            "target_axioms": axioms, "axiom_audit": "strict",
            "scanner_version": crate::zygote::ZYGOTE_SCANNER_VERSION,
            "replay_version": crate::zygote::ZYGOTE_REPLAY_VERSION,
        });
        if let Some((_, hash)) = pinned {
            receipt["kernel_type_hash"] = hash.as_str().into();
        }
        let receipt = serde_json::to_vec(&receipt)?;
        if !crate::lake_build::key_carries_degrade(key) {
            store.put_theorem_shard(toolchain, key, label, &receipt, dur_ms)?;
        }
        verified += 1;
    }
    Ok((hits, verified))
}

/// Bounds on an untrusted set, checked before any text is built from it: the discharge probe grows
/// with the square of the shard count, and every shard is one replay.
const MAX_CUT_SHARDS: usize = 256;
const MAX_CUT_SOURCE_BYTES: usize = 1 << 20;

fn cuts_rejected(stage: &str) -> String {
    format!("Untrusted subgoal cuts rejected at the {stage} stage")
}

/// Text gates on one shard, before anything is replayed: the hygiene scan, then "exactly one
/// `theorem <label> ...`" with none of the splitter's command words after it, nor `where` or
/// `rec` (auxiliary declarations), even inside the proof. A `.` belongs to a name, so `theorem
/// cut_0.evil` is not `cut_0`. So a shard cannot declare another name, open a scope or add a macro
/// or elaborator that would change how the shards and the probe replayed after it elaborate.
fn gate_cut_shard(label: &str, source: &str, name: &str) -> Result<()> {
    let clean = splitter::strip_lean_comments(source);
    let blocked = splitter::audit_hygiene(&clean).disallowed_items();
    let (hygiene, parse) = (cuts_rejected("hygiene"), cuts_rejected("parse"));
    anyhow::ensure!(
        blocked.is_empty(),
        "{hygiene}: shard `{label}` is not clean: {blocked:?}"
    );
    reject_cut_shard_effects(label, source)?;
    let word_break = |c: char| !(c.is_alphanumeric() || "_'!?.#".contains(c));
    let mut words = clean.split(word_break).filter(|word| !word.is_empty());
    let plain = label != name && !label.contains(['.', '#']);
    anyhow::ensure!(
        plain && words.next() == Some("theorem") && words.next() == Some(label),
        "{parse}: shard `{label}` must start with `theorem {label}`, a plain name other than `{name}`"
    );
    let extra = words.find(|word| {
        word.contains('#') || ["where", "rec"].contains(word) || splitter::COMMAND_START_WORDS.contains(word)
    });
    anyhow::ensure!(
        extra.is_none(),
        "{parse}: shard `{label}` holds more than its theorem (`{}`)",
        extra.unwrap_or_default()
    );
    Ok(())
}

/// Identifier segments that run or reach host code during elaboration, beyond what
/// `source_may_execute_elab_host_effects` and `source_may_read_host_state` already detect.
const CUT_SHARD_EFFECT_SEGMENTS: &[&str] = &[
    "run_tac",
    "run_cmd",
    "run_elab",
    "run_meta",
    "liftIO",
    "unsafe",
    "implemented_by",
    "extern",
    "initialize",
    "builtin_initialize",
    "IO",
    "BaseIO",
    "EIO",
    "evalExpr",
    "evalDecl",
];

/// Bubblewrap confines host effects. It cannot authenticate the worker's stdout:
/// arbitrary elaborator code could forge a successful reply and hence a CAS receipt.
/// Trust the toolchain, imported elaborators and source-of-record prefix/signature.
/// Admit only plain cuts, scanning even signatures before any cache lookup. This
/// conservative filter is defense in depth, not a verifier for arbitrary Lean plugins.
fn reject_cut_shard_effects(label: &str, source: &str) -> Result<()> {
    let clean = splitter::strip_lean_comments(source);
    let effect = CUT_SHARD_EFFECT_SEGMENTS
        .iter()
        .find(|seg| splitter::contains_lean_ident_segment(&clean, seg))
        .map(|seg| format!("`{seg}`"))
        .or_else(|| clean.contains("#eval").then(|| "`#eval`".to_string()))
        .or_else(|| {
            let runs = splitter::source_may_execute_elab_host_effects(source, true);
            let reads = splitter::source_may_read_host_state(source);
            (runs || reads).then(|| "elaboration-time code".to_string())
        });
    anyhow::ensure!(
        effect.is_none(),
        "{}: shard `{label}` could run {} during elaboration",
        cuts_rejected("effects"),
        effect.unwrap_or_default()
    );
    Ok(())
}

/// The discharge probe: the original signature, verbatim, proved by applying the shards in order,
/// each to the original binders by name and to every earlier cut (the promoted-hypothesis shape
/// `splitter::fission_theorem_have_blocks` emits), the last one, the conclusion, to all of them.
/// The kernel then checks the implication chain and the outer signature in one pass. A binder, an
/// instance binder included, named like a shard or `hcut<digits>` would shadow one in the probe's
/// body, so such a signature has no probe.
fn cut_discharge_probe(signature: &str, name: &str, labels: &[&str]) -> Result<String> {
    let stage = cuts_rejected("probe");
    let (declared, binders, instances) = splitter::theorem_signature_arg_names(signature)
        .with_context(|| format!("{stage}: `{name}` has no deterministic argument list"))?;
    let hcut_like = |b: &String| b.starts_with("hcut") && b[4..].parse::<usize>().is_ok();
    let shadows = |b: &String| hcut_like(b) || labels.contains(&b.as_str());
    anyhow::ensure!(
        declared == name && !binders.iter().chain(&instances).any(shadows),
        "{stage}: the signature must declare `{name}`, and no binder may shadow a shard or probe name"
    );
    let no_shards = || format!("{stage}: no shards");
    let (conclusion, cuts) = labels.split_last().with_context(no_shards)?;
    let args: String = binders.iter().map(|b| format!(" ({b} := {b})")).collect();
    let hyps = |count: usize| (0..count).map(|j| format!(" hcut{j}")).collect::<String>();
    let mut body = String::new();
    for (i, cut) in cuts.iter().enumerate() {
        body += &format!("  have hcut{i} := {cut}{args}{}\n", hyps(i));
    }
    body += &format!("  exact {conclusion}{args}{}\n", hyps(cuts.len()));
    Ok(format!("{} := by\n{body}", signature.trim_end()))
}

/// The environment the probe replays in (the prefix, then every shard in order) and the probe as a
/// replay item: `(step_label, receipt_key, source)`.
fn cut_discharge_item(
    toolchain: &str,
    imports: &[String],
    prefix: &str,
    name: &str,
    shards: &[(String, String)],
    probe: String,
) -> (String, (String, String, String)) {
    let mut chain = prefix.trim_end().to_string();
    for (_, source) in shards {
        chain += &format!("\n\n{}", source.trim());
    }
    let label = format!("{name}__discharge");
    let key = untrusted_cut_store_key(toolchain, imports, &chain, &label, &probe);
    (chain, (label, key, probe))
}

/// The single elaboration environment of an untrusted cut set, derived from its project the way
/// the sandboxed identity probe derives its own (`pr_verify::probe_lean_project_env` with
/// `is_untrusted`): the probe compiles under `lean_bin` with `LEAN_PATH = lean_path`, and every
/// replay runs that same `lean_bin` with `env_vars`, whose `LEAN_PATH` is `lean_path` and nothing
/// else, so the kernel hash the probe attests and the declarations the replays check live over
/// the same import closure.
#[derive(Debug)]
pub(crate) struct UntrustedCutEnv {
    pub(crate) toolchain: String,
    pub(crate) lean_path: String,
    pub(crate) env_vars: HashMap<String, String>,
    pub(crate) lean_bin: PathBuf,
}

impl UntrustedCutEnv {
    /// Resolve the environment of `project_dir`, failing closed when `file` would elaborate under
    /// Lean options: the probe applies them, the replays do not.
    pub(crate) fn resolve(project_dir: &Path, file: &Path) -> Result<Self> {
        let (cfg, lean_path, _) = crate::pr_verify::probe_lean_project_env(project_dir, true)?;
        let args = crate::module_builder::resolve_file_lean_args_in_package(&cfg.root_pkg, file);
        let options = crate::module_builder::filter_allowed_lean_args(args);
        anyhow::ensure!(
            options.is_empty(),
            "the project elaborates `{}` under Lean options {options:?} the replays do not apply",
            file.display()
        );
        let tools = crate::module_builder::ToolchainExecutables::from_lean(&cfg.lean_bin)?;
        let mut env_vars = HashMap::from([("LEAN_PATH".to_string(), lean_path.clone())]);
        tools.apply_env(&mut env_vars);
        Ok(Self {
            toolchain: cfg.toolchain,
            lean_path,
            env_vars,
            lean_bin: tools.lean,
        })
    }
}

/// Verify an UNTRUSTED, externally planned subgoal-cut shard set against the original theorem:
/// every shard replays in the kernel with no `sorry` stub exempt and a transitive axiom audit
/// (0 sorryAx even through a prefix lemma, provenance-pinned receipts), and a generated
/// discharge probe re-proves the original statement verbatim from the shard chain, so the kernel
/// checks the implication chain and the outer signature rather than a text heuristic.
///
/// `shards` are `(step_label, source)` pairs in chain order, the last the conclusion: each one
/// `theorem <step_label> <original binders> <earlier cuts as hypotheses> : <statement> := <proof>`
/// that replays alone over `prefix`. `signature` is `theorem <name> <binders> : <goal>` and
/// `prefix` the source before it, both as in the source of record; `project_dir` is its Lean
/// project. Fails closed, naming the first rejecting stage: `size` (over 256 shards or 1 MiB of
/// source), `hygiene`, `effects`, `parse`, `probe`, `env` (the project has no single replay environment, or
/// sets Lean options), `identity` (the sandboxed probe, which needs `bwrap`, cannot attest the
/// statement with no shard in scope), `shard replay`, `identity pin` (beside the shards the
/// statement has another kernel hash) and `discharge` (whose own reply must carry that hash too).
/// Receipt keys bind the digests of the modules `prefix` imports.
///
/// Elaborating untrusted text can run code, so every elaboration of it runs under `bwrap`: the
/// identity probe, and the shard replays, the identity pin and the discharge each in a fresh worker
/// spawned in a sandbox of its own ([`crate::zygote::UntrustedSandboxSpec`]) with the toolchain,
/// a read-only import snapshot, a fresh `/tmp`, no network and no caller
/// environment. Without a working `bwrap` the replays fail closed. The text gates in front defend
/// the logic of the chain, and the sandbox defends the host.
///
/// The probe, the shard replays and the discharge all elaborate in ONE environment, resolved here
/// from `project_dir` exactly as the sandboxed probe resolves it ([`UntrustedCutEnv`]): the
/// toolchain `lean-toolchain` pins, its `lean`, and the project's own `LEAN_PATH` with no caller
/// entry, so a caller cannot replay the shards over modules other than the ones the statement was
/// attested against. Replays run without the file's `leanOptions`, which the identity probe
/// applies: a project that sets elaboration options is rejected, never accepted.
#[allow(dead_code)]
pub(crate) fn verify_untrusted_subgoal_cuts(
    store: &mut TurboStore,
    project_dir: &Path,
    prefix: &str,
    signature: &str,
    name: &str,
    shards: &[(String, String)],
) -> Result<UntrustedCutsVerdict> {
    let bytes: usize = shards.iter().map(|(_, source)| source.len()).sum();
    anyhow::ensure!(
        shards.len() <= MAX_CUT_SHARDS && bytes <= MAX_CUT_SOURCE_BYTES,
        "{}: {} shards and {bytes} bytes exceed {MAX_CUT_SHARDS} shards or {MAX_CUT_SOURCE_BYTES} bytes",
        cuts_rejected("size"),
        shards.len()
    );
    for (label, source) in shards {
        gate_cut_shard(label, source, name)?;
    }
    let labels: Vec<&str> = shards.iter().map(|(label, _)| label.as_str()).collect();
    let probe = cut_discharge_probe(signature, name, &labels)?;
    let file = project_dir.join("UntrustedSubgoalCuts.lean");
    let env = UntrustedCutEnv::resolve(project_dir, &file).with_context(|| cuts_rejected("env"))?;
    let UntrustedCutEnv {
        toolchain,
        lean_path,
        env_vars,
        lean_bin,
    } = &env;
    let (toolchain, lean_path, lean_bin) = (toolchain.as_str(), lean_path.as_str(), &**lean_bin);
    let imports = compute_imported_olean_interface_hashes(prefix, project_dir, Some(lean_path));
    let (chain, discharge) = cut_discharge_item(toolchain, &imports, prefix, name, shards, probe);

    // The original statement as the source of record has it, with no shard in scope.
    let source = format!("{}\n{} := by sorry\n", prefix.trim_end(), signature.trim());
    let split = split_lean_source(&source, &[]);
    let attested = splitter::find_decl_shard_index(&split.shards, name)
        .and_then(|found| found.with_context(|| format!("`{name}` is not declared")))
        .and_then(|i| {
            let shard = &split.shards[i];
            confirm_decl_identity_with_budget(&source, shard, project_dir, &file, true, None)
        })
        .with_context(|| cuts_rejected("identity"))?;

    let sandbox = crate::zygote::UntrustedSandboxSpec {
        project_dir: project_dir.to_path_buf(),
    };
    // Degraded import hashes mark every cut key built below (`untrusted_cut_store_key`),
    // so the replays still run fail-closed and skip storing their receipts.
    let replay = |store: &mut TurboStore,
                  env: &str,
                  items: &[(String, String, String)],
                  pin: Option<&(String, String)>| {
        replay_untrusted_cuts_audited(
            store, toolchain, lean_path, env_vars, lean_bin, &sandbox, env, items, pin,
        )
    };
    let item = |(label, source): &(String, String)| {
        let key = untrusted_cut_store_key(toolchain, &imports, prefix, label, source);
        (label.clone(), key, source.clone())
    };
    let keyed: Vec<_> = shards.iter().map(item).collect();
    let (hits, _) =
        replay(store, prefix, &keyed, None).with_context(|| cuts_rejected("shard replay"))?;

    let stub = format!("{} := sorry", signature.trim_end());
    let reply = crate::zygote::probe_stub_decl_types_via_zygote(
        store,
        toolchain,
        lean_path,
        env_vars,
        lean_bin,
        &chain,
        &stub,
        &[],
        Some(&sandbox),
    )
    .with_context(|| cuts_rejected("identity pin"))?;
    anyhow::ensure!(
        reply.import_ok && reply.ok,
        "{}: the original statement does not elaborate beside the shards: {}",
        cuts_rejected("identity pin"),
        reply.errors.join("; ")
    );
    let expected = [(attested.decl_name, attested.kernel_type_hash.clone())];
    crate::zygote::verify_attested_decl_types(&reply.decl_types, &expected)
        .with_context(|| cuts_rejected("identity pin"))?;

    replay(store, &chain, &[discharge], expected.first())
        .with_context(|| cuts_rejected("discharge"))?;
    Ok(UntrustedCutsVerdict {
        shards_verified: shards.len(),
        hits,
        original_kernel_type_hash: attested.kernel_type_hash,
    })
}
