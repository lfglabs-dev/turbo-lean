use anyhow::{Context, Result};
use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Instant;

use crate::db::{self, TurboStore};
use crate::lake_build::{
    collect_lean_files, compute_imported_olean_interface_hashes, compute_shard_key_with_args,
    load_and_split_files_with_hashes_cached, load_verified_project_manifest, resolve_lake_env,
    resolve_lean_bin, resolve_remote_lean_path, resolve_replayed_prebuilt_module_import,
};
use crate::pack;
use crate::splitter::{self, split_lean_source};

use super::diagnostics::insert_allow_sorry_fields;
use super::identity::{confirm_file_decl_identities_with_budget, prewarm_local_check_zygote};
use super::single_file::check_single_file;
use super::{default_parallel_jobs, make_shard_receipt_bytes};

/// What the whole-file sub-runs said about persistence, folded for the directory summary.
/// A degrade skip in any sub-run is a persist-gate failure the directory reports (with the
/// first reason it carried); a policy-gated sub-run (verified without storing, on a healthy
/// env too) is COUNTED, and makes the directory read the same (false, not_due) signature;
/// a sub-run whose remote verify left items without rows (`partial`) makes the directory
/// partial; a sub-run whose summary could not be read is COUNTED as a contract violation,
/// its own flag, never a degrade, and also makes the directory partial (it fails closed:
/// the directory vouches for no rows the sub-run did not name); a sub-run that stored
/// makes the directory's own state `stored` when nothing else was owed.
#[derive(Debug, Default)]
pub(super) struct WholeRunsPersistence {
    pub(super) skipped_degraded: bool,
    pub(super) any_partial: bool,
    pub(super) any_stored: bool,
    pub(super) policy_unpersisted: usize,
    pub(super) contract_violations: usize,
    pub(super) degrade_reason: Option<String>,
}

/// What one sub-run's persistence pair means to the fold, or `None` for a summary that
/// broke the pairing rule (a missing field, or a pair no arm emits).
#[derive(Debug, PartialEq, Eq)]
pub(super) enum SubRunPersistence {
    Stored,
    NothingOwed,
    PolicyGated,
    SkippedDegraded,
    Partial,
}

pub(super) fn sub_run_persistence(
    persisted: Option<bool>,
    state: Option<&str>,
) -> Option<SubRunPersistence> {
    match (persisted?, state?) {
        (true, "stored") => Some(SubRunPersistence::Stored),
        (true, "not_due") => Some(SubRunPersistence::NothingOwed),
        (false, "not_due") => Some(SubRunPersistence::PolicyGated),
        (false, "skipped_degraded") => Some(SubRunPersistence::SkippedDegraded),
        (false, "partial") => Some(SubRunPersistence::Partial),
        _ => None,
    }
}

impl WholeRunsPersistence {
    /// Fold one sub-run's summary. Every check arm states its persistence outcome in a
    /// legal pairing, so a missing field or an illegal pair is an arm that broke the
    /// coverage rule: debug builds fail on it, and release reads it fail CLOSED through
    /// [`Self::absorb_class`], so the directory never claims more than the arms said.
    pub(super) fn absorb(&mut self, sf_json: &serde_json::Value) {
        let persisted = sf_json.get("receipts_persisted").and_then(|v| v.as_bool());
        let state = sf_json.get("receipts_persistence").and_then(|v| v.as_str());
        debug_assert!(
            persisted.is_some() && state.is_some(),
            "a check arm emitted a summary without its persistence fields"
        );
        let class = sub_run_persistence(persisted, state);
        debug_assert!(
            class.is_some(),
            "a sub-run summary carried an illegal persistence pair ({persisted:?}, {state:?})"
        );
        self.absorb_class(class, sf_json);
    }

    /// The fold step behind `absorb`'s two belts. An unreadable summary (`None`, reached
    /// only in release builds) is a contract violation, counted on its own flag and named
    /// on stderr with the sub-run's file. The directory note reads it as `partial`:
    /// persisted false, so the directory never claims rows it cannot vouch for, and no
    /// degrade reason, since the sub-run reported no environment cause and the directory
    /// must not invent one.
    pub(super) fn absorb_class(
        &mut self,
        class: Option<SubRunPersistence>,
        sf_json: &serde_json::Value,
    ) {
        match class {
            Some(SubRunPersistence::Stored) => self.any_stored = true,
            Some(SubRunPersistence::NothingOwed) => {}
            Some(SubRunPersistence::PolicyGated) => self.policy_unpersisted += 1,
            Some(SubRunPersistence::Partial) => self.any_partial = true,
            Some(SubRunPersistence::SkippedDegraded) => self.absorb_skip(sf_json),
            None => {
                self.contract_violations += 1;
                eprintln!(
                    "[turbo-lean] warning: the check summary for `{}` carried no legal persistence pair ({:?}, {:?}); the directory counts it as not persisted",
                    sf_json
                        .get("file")
                        .and_then(|v| v.as_str())
                        .unwrap_or("<unnamed sub-run>"),
                    sf_json.get("receipts_persisted"),
                    sf_json.get("receipts_persistence"),
                );
            }
        }
    }

    fn absorb_skip(&mut self, sf_json: &serde_json::Value) {
        self.skipped_degraded = true;
        if self.degrade_reason.is_none() {
            self.degrade_reason = sf_json
                .get("degrade_reason")
                .and_then(|v| v.as_str())
                .map(String::from);
        }
    }
}

/// The cross-file shard batch's half of the directory note, as the batch reports it:
/// `degraded`, whether the keys its mint skips gate on carry the degrade marker, with the
/// first `reason` they carry; `unmirrored`, the shards a remote verify covered that the
/// read-back of its rows found the directory's lookup would not serve; `stored`, whether
/// the batch left any shard a row the lookup serves: its own mints, or a remote verify's
/// rows the read-back found served. The zero-miss path has no batch and passes the
/// default: nothing degraded, unmirrored or stored.
#[derive(Clone, Copy, Debug, Default)]
pub(super) struct ShardBatchFacts<'a> {
    pub(super) degraded: bool,
    pub(super) reason: Option<&'a str>,
    pub(super) unmirrored: usize,
    pub(super) stored: bool,
}

/// What the directory note decided, for the human lines to read off the same facts the
/// JSON carries: `persisted` is the summary's bool; `shortfall` is true when receipts
/// that were due fell short (a degrade skip, a remote or sub-run shortfall, or a sub-run
/// summary the fold could not read), the one condition under which a line says "NOT all
/// persisted"; and `policy_gated_unpersisted` counts the files this run never stores by
/// policy (kernel-gate deferrals and sub-runs that paired themselves as policy-gated),
/// which the lines name on their own. A policy-gated file makes `persisted` false with no
/// shortfall: its receipts were never due.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct DirectoryReceipts {
    pub(super) persisted: bool,
    pub(super) shortfall: bool,
    pub(super) policy_gated_unpersisted: usize,
}

impl DirectoryReceipts {
    /// The word a miss-path line puts beside the shards it verified: "cached" unless
    /// receipts that were due fell short. Policy-gated files do not change it; the
    /// re-verify line names them.
    pub(super) fn misses_word(&self) -> &'static str {
        if self.shortfall {
            "NOT all persisted"
        } else {
            "cached"
        }
    }

    /// The clause the zero-miss modulo-sorry line adds after its hits: empty unless
    /// receipts that were due fell short.
    pub(super) fn shortfall_clause(&self) -> &'static str {
        if self.shortfall {
            ", NOT all persisted"
        } else {
            ""
        }
    }
}

/// The directory's persistence note, shared by both summaries and read off the facts its
/// two halves report: the shard batch (`batch`) and the folded sub-runs (`whole`).
/// Precedence: a degrade skip names its first reason; a remote shortfall (the shard
/// batch's, or a sub-run's own `partial`) or a sub-run summary that broke its contract
/// (counted as `contract_violations`) reads `partial`; a policy-gated file (a kernel-gate
/// deferral or a sub-run's own policy pairing) reads (false, not_due), the per-file
/// signature; otherwise the run stored what it owed or owed nothing. The bool is true only
/// when a repeat directory run finds every verify this one made. Writes three counts beside
/// the state: `policy_gated_unpersisted` always, and `remote_unmirrored` and
/// `contract_violations` only when nonzero, so a reader takes an absent key as 0. Returns
/// what it decided.
pub(super) fn note_directory_receipts(
    out_json: &mut serde_json::Value,
    whole: &WholeRunsPersistence,
    deferred_verified_files: usize,
    batch: ShardBatchFacts<'_>,
    subject: &Path,
) -> DirectoryReceipts {
    let policy_gated_unpersisted = deferred_verified_files + whole.policy_unpersisted;
    out_json["policy_gated_unpersisted"] = policy_gated_unpersisted.into();
    if batch.unmirrored > 0 {
        out_json["remote_unmirrored"] = batch.unmirrored.into();
    }
    if whole.contract_violations > 0 {
        out_json["contract_violations"] = whole.contract_violations.into();
    }
    let skipped = batch.degraded || whole.skipped_degraded;
    let partial = batch.unmirrored > 0 || whole.any_partial || whole.contract_violations > 0;
    let state = if skipped {
        super::ReceiptsPersistence::SkippedDegraded
    } else if partial {
        super::ReceiptsPersistence::Partial
    } else if policy_gated_unpersisted > 0 {
        super::ReceiptsPersistence::NotDue
    } else if batch.stored || whole.any_stored {
        super::ReceiptsPersistence::Stored
    } else {
        super::ReceiptsPersistence::NotDue
    };
    let persisted = super::note_receipts_persisted(
        out_json,
        !skipped && !partial && policy_gated_unpersisted == 0,
        state,
        skipped.then(|| {
            batch
                .reason
                .or(whole.degrade_reason.as_deref())
                .unwrap_or(crate::lake_build::UNKNOWN_DEGRADE_REASON)
        }),
        subject,
    );
    DirectoryReceipts {
        persisted,
        shortfall: skipped || partial,
        policy_gated_unpersisted,
    }
}

/// The human line the zero-miss directory path prints when no file used a sorry, chosen
/// from what its persistence note decided, so the line never claims more than the note:
/// "all cached" only when nothing verified and the note's bool is true; "NOT all
/// persisted" on the note's shortfall (a sub-run that skipped on a degrade or left a
/// shortfall, `partial` or a summary the fold could not read); otherwise the plain
/// verified line, with any policy-gated files named on the re-verify line after it. The
/// modulo-sorry line reads the same shortfall (`DirectoryReceipts::shortfall_clause`).
#[derive(Debug, PartialEq, Eq)]
pub(super) enum ZeroMissLine {
    AllCached,
    NotAllPersisted,
    Verified,
}

pub(super) fn zero_miss_line(
    whole_misses: usize,
    deferred_verified_files: usize,
    receipts: &DirectoryReceipts,
) -> ZeroMissLine {
    if whole_misses == 0 && deferred_verified_files == 0 && receipts.persisted {
        ZeroMissLine::AllCached
    } else if receipts.shortfall {
        ZeroMissLine::NotAllPersisted
    } else {
        ZeroMissLine::Verified
    }
}

/// The zero-miss path's JSON status, read off the same decision as its human line
/// ([`zero_miss_line`]): "all_shards_cached" only when that line is the all-cached one, so a
/// JSON reader is never told every shard was cached beside receipts read as not persisted.
/// A run that used a sorry keeps "verified_modulo_sorry".
pub(super) fn zero_miss_status(dir_used_sorry: bool, line: &ZeroMissLine) -> &'static str {
    if dir_used_sorry {
        "verified_modulo_sorry"
    } else if *line == ZeroMissLine::AllCached {
        "all_shards_cached"
    } else {
        "file_verified"
    }
}

/// Whether the directory's cross-file batch goes to the configured remote. Marked keys
/// never go on the wire, and neither does the search-path resolver's failure answer (the
/// sentinel), which the server would refuse after a round trip: both keep the batch local,
/// as the file and `--decl` arms do, and each names its decline on stderr. The degrade check
/// is the shared entrance the file and `--decl` arms use (`remote_entrance`); the search
/// path decides after it. A kernel a remote verify cannot stand for was declined before the
/// directory ran, so `remote_http` is already `None` under one, for the batch and for every
/// sub-run alike.
#[derive(Debug, PartialEq, Eq)]
pub(super) enum DirectoryRemote<'a> {
    NotConfigured,
    Send(&'a str),
    DeclinedForDegrade,
    DeclinedForSearchPath,
}

pub(super) fn directory_remote<'a>(
    remote_http: Option<&'a str>,
    any_degraded_key: bool,
    remote_lean_path: &str,
) -> DirectoryRemote<'a> {
    use super::RemoteEntrance as E;
    match super::remote_entrance(remote_http, any_degraded_key) {
        E::NotConfigured => DirectoryRemote::NotConfigured,
        E::DeclinedForDegrade => DirectoryRemote::DeclinedForDegrade,
        E::Send(_) if crate::module_builder::is_invalid_lean_path(remote_lean_path) => {
            DirectoryRemote::DeclinedForSearchPath
        }
        E::Send(url) => DirectoryRemote::Send(url),
    }
}

/// Whether the directory's lookup serves a shard from its `client-attested-v1:` row, the
/// row a remote verify leaves: the row must hold a trusted, completed, intact receipt that
/// names the shard's `decl` and the kernel type hash this run's own identity confirmation
/// gave it, under current verifier versions. It is the single-file lookup's test on the same
/// row (`has_attested_decl_receipt`), and the caller asks it only where that lookup reads the
/// attested form: a strictly clean file that is eligible for sharding, checked without
/// `--allow-sorry`. A row that fails it is a miss. The directory lookup writes nothing, so
/// the row stays where it is.
pub(super) fn attested_row_serves(
    store: &TurboStore,
    attested_key: &str,
    decl: &str,
    kernel_type_hash: &str,
) -> bool {
    store.has_attested_decl_receipt(attested_key, "trusted", decl, kernel_type_hash)
}

/// The kernel type hash of each of `shards` (all the shards of `file`, in split order), from
/// one identity confirmation over all of them. It is the call the single-file lookup makes
/// for the same file, so every hash comes from the probe that lookup would run.
fn confirm_file_kernel_type_hashes(
    src: &str,
    file: &Path,
    shards: &[splitter::TheoremShard],
    project_dir: &Path,
    started: Instant,
) -> Result<Vec<String>> {
    #[cfg(test)]
    {
        KERNEL_TYPE_CONFIRMS_FOR_TESTS.with(|n| n.set(n.get() + 1));
        if KERNEL_TYPE_CONFIRM_FAILS_FOR_TESTS.with(|f| f.get()) {
            anyhow::bail!("planted failure of the declaration identity confirmation");
        }
    }
    anyhow::ensure!(!src.is_empty(), "no source text for `{}`", file.display());
    let refs: Vec<&splitter::TheoremShard> = shards.iter().collect();
    let ids = confirm_file_decl_identities_with_budget(
        src,
        &refs,
        project_dir,
        file,
        false,
        Some(started),
    )?;
    anyhow::ensure!(
        ids.len() == shards.len(),
        "the identity confirmation of `{}` answered {} of {} declarations",
        file.display(),
        ids.len(),
        shards.len()
    );
    Ok(ids.into_iter().map(|id| id.kernel_type_hash).collect())
}

// Test-only probes of `confirm_file_kernel_type_hashes`, per thread: how many times it was
// entered, and a switch that makes it fail as an unconfirmable declaration would, so a test
// can drive the directory's failed-confirmation paths without a Lean input that builds but
// cannot be confirmed (the probe stubs only theorem proofs and falls back to the full
// declaration, so a file that builds confirms).
#[cfg(test)]
thread_local! {
    static KERNEL_TYPE_CONFIRMS_FOR_TESTS: std::cell::Cell<usize> =
        const { std::cell::Cell::new(0) };
    static KERNEL_TYPE_CONFIRM_FAILS_FOR_TESTS: std::cell::Cell<bool> =
        const { std::cell::Cell::new(false) };
}

/// Resets the entry count and sets the failure switch for the current thread, and clears
/// the switch on drop, so a failing assert cannot leave it set for a later step.
#[cfg(test)]
pub(super) struct KernelTypeConfirmProbe;

#[cfg(test)]
impl KernelTypeConfirmProbe {
    pub(super) fn new(fails: bool) -> Self {
        KERNEL_TYPE_CONFIRM_FAILS_FOR_TESTS.with(|f| f.set(fails));
        KERNEL_TYPE_CONFIRMS_FOR_TESTS.with(|n| n.set(0));
        Self
    }

    pub(super) fn entries(&self) -> usize {
        KERNEL_TYPE_CONFIRMS_FOR_TESTS.with(|n| n.get())
    }
}

#[cfg(test)]
impl Drop for KernelTypeConfirmProbe {
    fn drop(&mut self) {
        KERNEL_TYPE_CONFIRM_FAILS_FOR_TESTS.with(|f| f.set(false));
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn check_directory(
    store: &mut TurboStore,
    json_output: bool,
    emit_stdout: bool,
    kernel_prov: &crate::kernel::KernelProvenance,
    t0: &Instant,
    file: &Path,
    resolved_file: &Path,
    canon_dir: &Path,
    toolchain: &str,
    jobs: Option<usize>,
    remote_http: Option<&str>,
    allow_sorry: bool,
) -> Result<serde_json::Value> {
    let import_started = Instant::now();
    let dir_files = collect_lean_files(resolved_file);
    let build_missing = !crate::lake_build::worktree_auto_link_disabled(canon_dir)
        && crate::lake_build::has_lake_config(canon_dir);
    let fresh_res = crate::lake_build::ensure_project_imports_fresh_for_check_with_options(
        canon_dir,
        &dir_files,
        build_missing,
        jobs,
    );
    if fresh_res.is_err() && allow_sorry {
        crate::lake_build::purge_sorry_artifacts_after_allow_sorry_failure(canon_dir, &dir_files);
    }
    fresh_res?;
    let import_res = crate::module_builder::ensure_imported_oleans_replayed_with_options(
        store,
        canon_dir,
        &dir_files,
        allow_sorry,
    );
    if import_res.is_err() && allow_sorry {
        crate::lake_build::purge_sorry_artifacts_after_allow_sorry_failure(canon_dir, &dir_files);
    }
    import_res?;
    crate::phase_timing::record_active_span_since("import_refresh", import_started);
    let _lean_phase = crate::zygote::LeanPhaseGuard::start();
    let split_started = Instant::now();
    let mut dir_hasher = blake3::Hasher::new();
    dir_hasher.update(b"dir-check-v2\n");
    dir_hasher.update(crate::TURBO_LEAN_BUILD_EPOCH.as_bytes());
    dir_hasher.update(b"\n");
    dir_hasher.update(toolchain.as_bytes());

    let dir_pkg_cfg = crate::module_builder::optional_package_config(canon_dir)?;
    let (split_entries, split_cache_hits) =
        load_and_split_files_with_hashes_cached(store, &dir_files)?;
    let mut parsed_files = Vec::with_capacity(split_entries.len());
    let kernel_audit_digest = kernel_prov.shard_cache_digest();
    let mut all_shard_keys = Vec::new();
    let mut whole_files: Vec<PathBuf> = Vec::new();
    let tainted_sorry_paths = if allow_sorry {
        crate::lake_build::workspace_tainted_sorry_paths(canon_dir, &dir_files)
    } else {
        HashSet::new()
    };

    for (lf, src_blake3, src, split) in split_entries {
        let rel = lf.strip_prefix(canon_dir).unwrap_or(&lf);
        dir_hasher.update(rel.to_string_lossy().as_bytes());
        dir_hasher.update(b":");
        dir_hasher.update(split.interface_hash.as_bytes());
        dir_hasher.update(b"\n");

        let lf_canon = lf.canonicalize().unwrap_or_else(|_| lf.clone());
        if split.has_ambiguous_scope || allow_sorry
            && split.hygiene.is_clean_modulo_sorry()
            && (!split.hygiene.is_clean_for_certification()
                || tainted_sorry_paths.contains(&lf_canon))
        {
            whole_files.push(lf);
            continue;
        }

        let file_lean_args = dir_pkg_cfg
            .as_ref()
            .map(|pkg| crate::module_builder::resolve_file_lean_args_in_package(pkg, &lf))
            .unwrap_or_default();
        let mut file_keys = Vec::with_capacity(split.shards.len());
        for s in &split.shards {
            let k = compute_shard_key_with_args(
                toolchain,
                s,
                &file_lean_args,
                kernel_audit_digest.as_deref(),
            );
            all_shard_keys.push(k.clone());
            file_keys.push(k);
        }
        parsed_files.push((lf, src_blake3, src, split, file_keys, file_lean_args));
    }

    let dir_interface_hash = dir_hasher.finalize().to_hex().to_string();
    let dirty: Vec<String> = parsed_files
        .iter()
        .filter(|(_, _, _, split, _, _)| {
            if allow_sorry {
                !split.hygiene.is_clean_modulo_sorry()
                    && !split.hygiene.is_clean_or_deferred_to_kernel_gate()
            } else {
                !split.hygiene.is_clean_or_deferred_to_kernel_gate()
            }
        })
        .map(|(lf, _, _, split, _, _)| {
            let items = if allow_sorry {
                split.hygiene.disallowed_items_modulo_sorry()
            } else {
                split.hygiene.disallowed_items()
            };
            format!("{}: {}", lf.display(), items.join(", "))
        })
        .collect();
    if !dirty.is_empty() {
        if allow_sorry {
            crate::lake_build::purge_sorry_artifacts_after_allow_sorry_failure(
                canon_dir, &dir_files,
            );
        }
        anyhow::bail!("Soundness hygiene violation in {}", dirty.join("; "));
    }
    crate::phase_timing::record_active_span_since("split_and_hygiene", split_started);

    let mut dir_used_sorry = false;
    let mut dir_sorry_decls: Vec<String> = Vec::new();
    let mut whole_hits = 0usize;
    let mut whole_misses = 0usize;
    let mut whole_persistence = WholeRunsPersistence::default();
    for sf in &whole_files {
        let sorry_prep_started = Instant::now();
        let mut sf_src =
            fs::read_to_string(sf).with_context(|| format!("Failed to read {}", sf.display()))?;
        let sf_canon = sf.canonicalize().unwrap_or_else(|_| sf.clone());
        let sf_deps = compute_imported_olean_interface_hashes(&sf_src, canon_dir, None);
        let sf_split = split_lean_source(&sf_src, &sf_deps);
        let sf_b3 = blake3::hash(sf_src.as_bytes()).to_hex().to_string();
        crate::phase_timing::record_active_span_since("split_and_hygiene", sorry_prep_started);
        let sf_res = check_single_file(
            store,
            true,
            false,
            false,
            kernel_prov,
            t0,
            sf,
            sf,
            &sf_canon,
            canon_dir,
            toolchain,
            &mut sf_src,
            Some(sf_b3.as_str()),
            &sf_split,
            0,
            jobs,
            true,
            remote_http,
            allow_sorry,
            None,
            None,
        );
        if sf_res.is_err() && allow_sorry {
            crate::lake_build::purge_sorry_artifacts_after_allow_sorry_failure(
                canon_dir, &dir_files,
            );
        }
        let sf_json = sf_res?;
        whole_hits += sf_json
            .get("shard_hits")
            .and_then(|v| v.as_u64())
            .unwrap_or(0) as usize;
        whole_misses += sf_json
            .get("shard_misses")
            .and_then(|v| v.as_u64())
            .unwrap_or(0) as usize;
        // Each whole-file run's persistence outcome is ITS publish gate's own answer;
        // the directory's own key read below sees only the shard-level uncached keys,
        // so the sub-runs' states are folded in here (see `WholeRunsPersistence`).
        whole_persistence.absorb(&sf_json);
        if sf_json
            .get("used_sorry")
            .and_then(|v| v.as_bool())
            .unwrap_or(false)
        {
            dir_used_sorry = true;
        }
        if let Some(arr) = sf_json.get("sorry_decls").and_then(|v| v.as_array()) {
            for item in arr.iter().filter_map(|x| x.as_str()) {
                let s = item.to_string();
                if !dir_sorry_decls.contains(&s) {
                    dir_sorry_decls.push(s);
                }
            }
        }
    }

    let mut cas_lookup_started = Instant::now();
    // The plain keys and, unless the run is `--allow-sorry`, each key's
    // `client-attested-v1:` form, the row a remote verify leaves. The single-file lookup
    // reads both forms, and serves the attested one only without `--allow-sorry`.
    let mut lookup_keys = all_shard_keys;
    if !allow_sorry {
        let attested: Vec<String> = lookup_keys
            .iter()
            .map(|k| pack::client_attested_receipt_key(k))
            .collect();
        lookup_keys.extend(attested);
    }
    let cached_map = store.batch_get_theorem_shards_readonly(&lookup_keys, "trusted")?;

    let mut total_hits = 0usize;
    let mut uncached_files = Vec::new();
    let mut deferred_kernel_gate_files = Vec::new();
    // Per shard key, the kernel type hash this run's identity confirmation gave the shard,
    // which a remote request carries as the item's expected type. Beside it, the files whose
    // shards the attested form may serve but whose confirmation has not run (no attested row
    // was there to serve), with all their shards and keys: the remote branch below confirms
    // them only when the batch goes to the remote.
    let mut confirmed_kths: HashMap<String, String> = HashMap::new();
    #[allow(clippy::type_complexity)]
    let mut unconfirmed_attestable: HashMap<
        PathBuf,
        (Vec<splitter::TheoremShard>, Vec<String>),
    > = HashMap::new();
    for (lf, src_blake3, mut src, split, file_keys, file_lean_args) in parsed_files {
        let file_hygiene_clean = split.hygiene.is_clean_for_certification();
        if !file_hygiene_clean {
            let names: HashSet<String> = split.shards.iter().map(|s| s.rooted_name()).collect();
            deferred_kernel_gate_files.push((lf, src, names, file_lean_args));
            continue;
        }
        // Every file here is strictly clean. One that is also eligible for sharding, in a run
        // without `--allow-sorry`, is exactly a file the single-file lookup serves attested
        // rows for (each row that passes its test); for any other, a plain row is the only
        // hit.
        let attestable = !allow_sorry && split.eligible_for_sharding;
        let attested_present =
            |k: &str| cached_map.contains_key(&pack::client_attested_receipt_key(k));
        let has_candidate = attestable
            && file_keys
                .iter()
                .any(|k| !cached_map.contains_key(k) && attested_present(k));
        // A shard with no plain row but an attested one is a candidate. The file's kernel
        // type hashes come from the single-file lookup's own confirmation call, over all its
        // shards. A failed confirmation makes the candidates misses (the shards verify
        // below, as any miss does) and never fails the run.
        let mut file_kths: Option<Vec<String>> = None;
        let mut confirm_failed = false;
        if has_candidate {
            // The confirmation records its own `identity_probe` phase, and spans add up per
            // name, so the lookup's span stops before it and restarts after it: the probe's
            // time is counted once, under its own name.
            crate::phase_timing::record_active_span_since("cas_lookup", cas_lookup_started);
            let confirmed = if src.is_empty() {
                fs::read_to_string(&lf)
                    .with_context(|| format!("Failed to read {}", lf.display()))
                    .map(|s| src = s)
            } else {
                Ok(())
            }
            .and_then(|()| {
                confirm_file_kernel_type_hashes(&src, &lf, &split.shards, canon_dir, *t0)
            });
            match confirmed {
                Ok(kths) => file_kths = Some(kths),
                Err(e) => {
                    confirm_failed = true;
                    eprintln!(
                        "[turbo-lean] warning: could not confirm the declaration identities of `{}` ({e:#}); its client-attested receipts are not served this run",
                        lf.display()
                    );
                }
            }
            cas_lookup_started = Instant::now();
        }
        // Only the remote branch reads this map, and it runs only with a remote configured,
        // so a local run skips cloning the file's shards into it.
        if remote_http.is_some()
            && attestable
            && file_kths.is_none()
            && !confirm_failed
            && file_keys.iter().any(|k| !cached_map.contains_key(k))
        {
            unconfirmed_attestable.insert(lf.clone(), (split.shards.clone(), file_keys.clone()));
        }
        let mut file_uncached = Vec::new();
        for (idx, shard) in split.shards.into_iter().enumerate() {
            let k = file_keys[idx].clone();
            let kth = file_kths.as_ref().map(|kths| kths[idx].as_str());
            let served = cached_map.contains_key(&k)
                || kth.is_some_and(|kth| {
                    attested_present(&k)
                        && attested_row_serves(
                            store,
                            &pack::client_attested_receipt_key(&k),
                            shard.decl_name(),
                            kth,
                        )
                });
            if served {
                total_hits += 1;
            } else {
                if let Some(kth) = kth {
                    confirmed_kths.insert(k.clone(), kth.to_string());
                }
                file_uncached.push((k, shard));
            }
        }
        if !file_uncached.is_empty() {
            uncached_files.push((lf, src_blake3, src, file_uncached, file_lean_args));
        }
    }
    crate::phase_timing::record_active_span_since("cas_lookup", cas_lookup_started);

    let deferred_verified_files = deferred_kernel_gate_files.len();
    if !deferred_kernel_gate_files.is_empty() {
        let deferred_elab_started = Instant::now();
        let (def_env_vars, _) = resolve_lake_env(store, canon_dir)?;
        let def_lean_bin = resolve_lean_bin(canon_dir)?;
        for (lf, mut src, names, file_lean_args) in deferred_kernel_gate_files {
            if src.is_empty() {
                src = fs::read_to_string(&lf).with_context(|| {
                    format!(
                        "Failed to read deferred policy-gated file `{}`",
                        lf.display()
                    )
                })?;
            }
            let (out, _) = crate::zygote::run_audited_lean_shard_at_with_types_report(
                &store.root,
                &store.fast_staging_dir(),
                Path::new(&def_lean_bin),
                &def_env_vars,
                Some(canon_dir),
                Some(&lf),
                &src,
                &names,
                false,
                &[],
                &file_lean_args,
                Some(crate::zygote::remaining_timeout_ms(None, *t0)),
            )?;
            if !out.status.success() {
                let stderr = String::from_utf8_lossy(&out.stderr);
                let stdout = String::from_utf8_lossy(&out.stdout);
                anyhow::bail!(
                    "Directory check failed in {}:\n{}\n{}",
                    lf.display(),
                    stdout,
                    stderr
                );
            }
        }
        crate::phase_timing::record_active_span_since("elaboration", deferred_elab_started);
    }

    let total_misses: usize = uncached_files.iter().map(|(_, _, _, u, _)| u.len()).sum();
    if total_misses == 0 {
        let elapsed_ms = t0.elapsed().as_millis();
        let combined_hits = total_hits + whole_hits;
        let combined_misses = whole_misses;
        // The status is set from the note's decision below (`zero_miss_status`).
        let mut out_json = serde_json::json!({
            "status": "file_verified",
            "file": file.display().to_string(),
            "files_checked": dir_files.len(),
            "file_split_cache_hits": split_cache_hits,
            "shard_hits": combined_hits,
            "shard_misses": combined_misses,
            "interface_hash": dir_interface_hash,
            "elapsed_ms": elapsed_ms
        });
        insert_allow_sorry_fields(&mut out_json, allow_sorry, dir_used_sorry, &dir_sorry_decls);
        // No shard-level misses exist on this path, so the whole-file runs' own states and
        // the kernel-gate deferrals are the whole truth: hits were persisted when they were
        // made, and a whole-file run that verified without minting said so in its own
        // summary.
        let receipts = note_directory_receipts(
            &mut out_json,
            &whole_persistence,
            deferred_verified_files,
            ShardBatchFacts::default(),
            file,
        );
        let policy_gated_unpersisted = receipts.policy_gated_unpersisted;
        kernel_prov.insert_json_fields(&mut out_json);
        // The sub-runs never print their own lines (this call passes emit_stdout off),
        // and a policy deferral has no stderr reason, so the directory's lines carry both
        // facts, read off what the note decided (`zero_miss_line`, and the same shortfall
        // on the modulo-sorry line).
        let line = zero_miss_line(whole_misses, deferred_verified_files, &receipts);
        out_json["status"] = zero_miss_status(dir_used_sorry, &line).into();
        if emit_stdout {
            if json_output {
                println!("{}", serde_json::to_string_pretty(&out_json)?);
            } else if dir_used_sorry {
                println!(
                    "[turbo-lean] VERIFIED MODULO SORRY {} files in {} ({} sorry decl(s): [{}], {} clean hits{}, {} ms)",
                    dir_files.len(),
                    file.display(),
                    dir_sorry_decls.len(),
                    dir_sorry_decls.join(", "),
                    combined_hits,
                    receipts.shortfall_clause(),
                    elapsed_ms
                );
            } else if line == ZeroMissLine::AllCached {
                println!(
                    "[turbo-lean] ALL {} THEOREM SHARDS CACHED across {} files in {} ({} ms)",
                    combined_hits,
                    dir_files.len(),
                    file.display(),
                    elapsed_ms
                );
            } else if line == ZeroMissLine::NotAllPersisted {
                println!(
                    "[turbo-lean] VERIFIED {} files in {} ({} shard hits, NOT all persisted, {} ms)",
                    dir_files.len(),
                    file.display(),
                    combined_hits,
                    elapsed_ms
                );
            } else {
                // Policy-gated files are counted once, on the re-verify line below.
                println!(
                    "[turbo-lean] DIRECTORY VERIFIED across {} files in {} ({} shard hits, {} ms)",
                    dir_files.len(),
                    file.display(),
                    combined_hits,
                    elapsed_ms
                );
            }
            if !json_output && policy_gated_unpersisted > 0 {
                println!(
                    "[turbo-lean] {policy_gated_unpersisted} file(s) re-verify every run (policy-gated / sorry)"
                );
            }
        }
        // The one warm not gated on `went_remote`. No shard batch ran here: any shard-level
        // miss was a whole-file sub-run, whose own local arm decides its warm. The verifies
        // this path does run itself are the kernel-gate deferrals above, which run locally on
        // every run whether or not a remote is configured; the warm still keeps the
        // configured-remote gate, so with a remote configured they run on a cold daemon,
        // because the remote stays the route the next run's shard misses take. (A remote
        // declined for this run's kernel is already `None` here, so such a run warms: its
        // later runs decline the same way.)
        if remote_http.is_none() && !crate::zygote::daemon_disabled() {
            let mut fast_ev = HashMap::new();
            fast_ev.insert(
                "LEAN_PATH".to_string(),
                resolve_remote_lean_path(canon_dir, None),
            );
            pack::warm_local_zygote_daemon_nonblocking(store, &fast_ev);
        }
        crate::phase_timing::record_active_phase("dependent_recheck", || {
            crate::lake_build::recheck_dependents_if_nonlocal_with_options(
                store,
                canon_dir,
                resolved_file,
                allow_sorry,
            )
        })?;
        return Ok(out_json);
    }

    let t0 = &prewarm_local_check_zygote(store, canon_dir, toolchain, t0)?;
    let elab_started = Instant::now();
    let effective_jobs = default_parallel_jobs(jobs).min(uncached_files.len());
    let _staging_dir = store.fast_staging_dir();
    let pid = std::process::id();

    let proj_build_verified = remote_http.is_none()
        && load_verified_project_manifest(canon_dir).is_some_and(|manifest| {
            uncached_files.iter().all(|(lf, sb, _, _, _)| {
                !sb.is_empty()
                    && crate::lake_build::is_file_and_imports_verified_in_manifest(
                        canon_dir, lf, sb, &manifest,
                    )
                    && resolve_replayed_prebuilt_module_import(store, canon_dir, lf).is_some()
            })
        });

    if !proj_build_verified {
        for (lf, _sb, src, _, _) in &mut uncached_files {
            if src.is_empty() {
                *src = fs::read_to_string(&*lf).unwrap_or_default();
            }
        }
    }
    #[allow(clippy::type_complexity)]
    let uncached_files: Vec<(
        PathBuf,
        String,
        Vec<(String, splitter::TheoremShard)>,
        Vec<String>,
    )> = uncached_files
        .into_iter()
        .map(|(lf, _sb, src, fu, fa)| (lf, src, fu, fa))
        .collect();

    let mut cross_eligible = Vec::with_capacity(uncached_files.len());
    let mut cross_shared_args: Option<Vec<String>> = None;
    for (lf, src, file_uncached, file_lean_args) in &uncached_files {
        match &cross_shared_args {
            None => cross_shared_args = Some(file_lean_args.clone()),
            Some(prev) if prev != file_lean_args => break,
            Some(_) => {}
        }
        let canon_lf = lf.canonicalize().unwrap_or_else(|_| lf.clone());
        if let Some(mod_imp) = resolve_replayed_prebuilt_module_import(store, canon_dir, &canon_lf)
        {
            let uncached_names: HashSet<String> = file_uncached
                .iter()
                .map(|(_, sh)| sh.rooted_name())
                .collect();
            if splitter::can_use_fast_olean_import(src, &uncached_names) {
                cross_eligible.push((mod_imp, src.as_str(), file_uncached));
            }
        }
    }

    // This fast arm resolves NO env at all, so it reports `lake_env_cache_hit` false
    // whatever the store's warmth (`remote_lean_path_from_store`).
    let (env_vars, env_cache_hit) = if proj_build_verified
        && remote_http.is_none()
        && cross_eligible.len() == uncached_files.len()
    {
        (HashMap::new(), false)
    } else {
        resolve_lake_env(store, canon_dir)?
    };
    let lean_bin = resolve_lean_bin(canon_dir)?;

    // The directory arm's persisted truth, read off the SAME marker its mint skips gate on:
    // a marked key verified but was never minted, so "misses cached" must not claim it, and
    // marked keys never go on the wire (the server's store refuses them as the local one
    // does, so a remote verify could seed no shared cache; the local cross and per-file
    // paths verify fail-closed and skip the mint), which one stderr line says when a remote
    // is configured. One read answers both: the marker reader finds the marker anywhere in
    // a key (derived key forms embed it mid-string) and names the reason it carries, so
    // "degraded" and "which reason" cannot disagree.
    let dir_degrade_reason = uncached_files
        .iter()
        .flat_map(|(_, _, file_uncached, _)| file_uncached.iter())
        .find_map(|(k, _)| crate::lake_build::degrade_reason_in(k));
    let any_degraded_key = dir_degrade_reason.is_some();
    // What a remote cross-file verify left for this arm's next lookup, read back from the
    // store after an `ok` reply: the shards that lookup would not serve, and those it would.
    // Both stay 0 on every local path.
    let mut remote_unmirrored = 0usize;
    let mut remote_served = 0usize;

    #[allow(clippy::type_complexity)]
    let mut cross_verified_items: Option<Vec<(String, String, Vec<u8>, i64)>> = None;
    let mut cross_zygote_err: Option<anyhow::Error> = None;
    let mut cross_verify_mode = "cross_file_coalesced_shards";
    // Whether this run's own batch went to the remote. Only then is the local daemon left
    // cold after this batch: a declined or unconfigured remote verifies locally, and so does
    // the next run. (The zero-miss path above, which verifies nothing itself, keeps its
    // configured-remote gate.)
    let mut went_remote = false;
    let lean_path_str = if proj_build_verified
        && remote_http.is_none()
        && cross_eligible.len() == uncached_files.len()
    {
        String::new()
    } else {
        resolve_remote_lean_path(canon_dir, Some(&env_vars))
    };
    if cross_eligible.len() == uncached_files.len() {
        let cross_args = cross_shared_args.unwrap_or_default();
        let shard_ref_vecs: Vec<Vec<&splitter::TheoremShard>> = cross_eligible
            .iter()
            .map(|(_, _, fu)| fu.iter().map(|(_, sh)| sh).collect())
            .collect();
        let cross_inputs: Vec<(&str, &str, &[&splitter::TheoremShard])> = cross_eligible
            .iter()
            .enumerate()
            .map(|(i, (m, s, _))| (m.as_str(), *s, shard_ref_vecs[i].as_slice()))
            .collect();
        let cross_src = splitter::build_cross_file_coalesced_shard(&cross_inputs);
        let remote = directory_remote(remote_http, any_degraded_key, &lean_path_str);
        match remote {
            DirectoryRemote::DeclinedForDegrade => {
                super::note_remote_declined_for_degrade(file, dir_degrade_reason)
            }
            DirectoryRemote::DeclinedForSearchPath => {
                super::note_remote_declined_for_search_path(file)
            }
            DirectoryRemote::NotConfigured | DirectoryRemote::Send(_) => {}
        }
        if let DirectoryRemote::Send(remote_url) = remote {
            // Each item carries its shard's confirmed kernel type hash as its expected type,
            // as the single-file keyed arm's items do, so the offload helper publishes an
            // item's attested row only when the reply attests that type, and under it (an
            // `ok` reply that misses an expected type is an error from the helper, and the
            // batch then verifies on the local arms below). The lookup above confirmed the files it found attested rows for; every other file
            // the attested form may serve is confirmed here, once, over all its shards (the
            // same call). A file whose confirmation fails, and any file the attested form is
            // not served for (one not eligible for sharding, or any file of an
            // `--allow-sorry` run), sends its items with no expected type, so they read back
            // below as not served.
            for (lf, src, _, _) in &uncached_files {
                let Some((shards, keys)) = unconfirmed_attestable.remove(lf) else {
                    continue;
                };
                match confirm_file_kernel_type_hashes(src, lf, &shards, canon_dir, *t0) {
                    Ok(kths) => confirmed_kths.extend(keys.into_iter().zip(kths)),
                    Err(e) => eprintln!(
                        "[turbo-lean] warning: could not confirm the declaration identities of `{}` ({e:#}); its items go to the remote with no expected kernel types, so this run reports their receipts as not persisted",
                        lf.display()
                    ),
                }
            }
            // Each request item and its shard's own decl name, the name the lookup passes,
            // come out of one map, so the read-back below pairs them one to one.
            let (req_items, req_decls): (Vec<pack::CheckShardBatchItem>, Vec<&str>) =
                uncached_files
                    .iter()
                    .flat_map(|(_, _, file_uncached, _)| file_uncached.iter())
                    .map(|(k, sh)| {
                        let item = pack::CheckShardBatchItem {
                            shard_key: k.clone(),
                            decl_name: sh.rooted_name(),
                            prefix_env_hash: sh.prefix_env_hash.clone(),
                            stmt_hash: sh.stmt_hash.clone(),
                            proof_hash: sh.proof_hash.clone(),
                            expected_kernel_type_hash: confirmed_kths.get(k).cloned(),
                        };
                        (item, sh.decl_name())
                    })
                    .unzip();
            // A request that fails (an `ok` reply that misses an expected type among the
            // causes) or a reply that is not `ok` leaves no verdict to use: the batch verifies
            // on the local arms below, and one stderr line says so, naming the cause, since
            // the summary would show it only through its `mode`.
            match pack::offload_check_shards_batch_http(
                store,
                remote_url,
                &req_items,
                &cross_src,
                "trusted",
                toolchain,
                &lean_path_str,
                &cross_args,
            ) {
                Err(e) => super::note_remote_verify_fell_back(file, &format!("{e:#}")),
                Ok(resp) if !resp.ok => super::note_remote_verify_fell_back(
                    file,
                    &super::not_ok_reply_cause(resp.error.as_deref(), &resp.stderr),
                ),
                Ok(_) => {
                    // On `ok` the offload helper publishes LOCAL
                    // `client-attested-v1:<shard_key>` rows through the gated batch entrance,
                    // only for items the reply attested, and this arm's lookup serves those
                    // rows on a repeat run under the single-file lookup's own test. So the
                    // stored half reads the rows BACK through that test
                    // (`items_lookup_would_not_serve`, with the attested form served where
                    // the lookup reads it: no `--allow-sorry`). An item with no expected type,
                    // a row the reply did not leave, or a read that failed counts as
                    // unmirrored and makes the summary `partial`; the items it serves count
                    // as stored. `req_items` and `req_decls` are the two halves of one unzip,
                    // so this pairs every item with its own shard's name and drops none.
                    cross_verify_mode = "remote_cross_file_coalesced_shards";
                    went_remote = true;
                    cross_verified_items = Some(Vec::new());
                    let lookups: Vec<(&pack::CheckShardBatchItem, &str)> =
                        req_items.iter().zip(req_decls.iter().copied()).collect();
                    remote_unmirrored =
                        super::items_lookup_would_not_serve(store, &lookups, !allow_sorry, file);
                    remote_served = lookups.len().saturating_sub(remote_unmirrored);
                }
            }
        }

        if cross_verified_items.is_none() {
            let cross_t0 = Instant::now();
            let cross_names: HashSet<String> = uncached_files
                .iter()
                .flat_map(|(_, _, fu, _)| fu.iter().map(|(_, sh)| sh.rooted_name()))
                .collect();
            let zreq = pack::CheckShardHttpRequest {
                decl: "__batch__".to_string(),
                shard_key: format!("cross_batch_{}", pid),
                shard_source: cross_src.clone(),
                interface_hash: String::new(),
                prefix_env_hash: String::new(),
                stmt_hash: String::new(),
                proof_hash: String::new(),
                toolchain: toolchain.to_string(),
                lean_path: lean_path_str.clone(),
                skip_cas_lock: true,
                allowed_axioms: Some(splitter::extra_allowed_axiom_patterns()),
                lean_args: cross_args.clone(),
                targets: cross_names.iter().cloned().collect(),
                expected_kernel_type_hash: None,
            };
            let mut cross_ok = proj_build_verified;
            if !cross_ok {
                match pack::try_local_zygote_check_shard_detailed(store, &env_vars, &zreq) {
                    Ok(Some(_)) => cross_ok = true,
                    Ok(None) => {
                        let cross_files: Vec<&Path> = uncached_files
                            .iter()
                            .map(|(lf, _, _, _)| lf.as_path())
                            .collect();
                        cross_ok = crate::zygote::run_audited_lean_shard_from_files(
                            store,
                            Path::new(&lean_bin),
                            &env_vars,
                            Some(canon_dir),
                            &crate::zygote::shard_origin_label(&cross_files),
                            &cross_src,
                            &cross_names,
                            &cross_args,
                            Some(crate::zygote::remaining_timeout_ms(None, *t0)),
                        )?
                        .status
                        .success();
                    }
                    Err(e) => cross_zygote_err = Some(e),
                }
            }
            if cross_ok {
                let dur_ms =
                    (cross_t0.elapsed().as_millis() as i64 / (total_misses as i64).max(1)).max(1);
                let now = db::now_unix();
                let mut items = Vec::with_capacity(total_misses);
                for (_, _, file_uncached, _) in &uncached_files {
                    for (k, sh) in file_uncached {
                        // The verify above covered these shards; only the persist is
                        // skipped — a degraded receipt's keys are unique to this one
                        // computation. ONE check in both mint arms, the KEY's marker:
                        // the key is what the store gates on, so the skip cannot drift
                        // from the enforcement.
                        if crate::lake_build::key_carries_degrade(k) {
                            continue;
                        }
                        let receipt = make_shard_receipt_bytes(
                            sh.decl_name(),
                            &sh.prefix_env_hash,
                            &sh.stmt_hash,
                            &sh.proof_hash,
                            now,
                        )?;
                        items.push((k.clone(), sh.decl_name().to_string(), receipt, dur_ms));
                    }
                }
                cross_verified_items = Some(items);
            }
        }
    }

    let (all_batch_items, dir_verify_mode) = if let Some(items) = cross_verified_items {
        (items, cross_verify_mode)
    } else {
        let local_zygote_url = pack::ensure_local_zygote_daemon(store, &env_vars);
        if local_zygote_url.is_none() {
            if let Some(e) = cross_zygote_err {
                return Err(e);
            }
        }
        let store_root = store.root.as_path();
        let next_file_idx = std::sync::atomic::AtomicUsize::new(0);
        type DirBatchItem = (String, String, Vec<u8>, i64);
        let worker_results: Vec<Result<Vec<DirBatchItem>>> = std::thread::scope(|s| {
            let mut handles = Vec::with_capacity(effective_jobs);
            for _w in 0..effective_jobs {
                let next_ref = &next_file_idx;
                let files_ref = &uncached_files;
                let canon_ref = canon_dir;
                let env_ref = &env_vars;
                let lean_bin_ref = &lean_bin;
                let z_url_ref = local_zygote_url.as_deref();
                let tc_ref = toolchain;
                let lp_ref = &lean_path_str;
                let lean_phase = crate::zygote::lean_phase_mark();

                handles.push(s.spawn(move || -> Result<Vec<DirBatchItem>> {
                    let _lean_phase = crate::zygote::LeanPhaseGuard::resume(lean_phase);
                    let worker_store = TurboStore::open(Some(store_root))?;
                    let mut items = Vec::new();
                    loop {
                        let f_idx = next_ref.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                        if f_idx >= files_ref.len() {
                            break;
                        }
                        let (ref lf, ref src, ref file_uncached, ref file_lean_args) =
                            files_ref[f_idx];
                        let canon_lf = lf.canonicalize().unwrap_or_else(|_| lf.clone());
                        let uncached_names: HashSet<String> = file_uncached
                            .iter()
                            .map(|(_, sh)| sh.rooted_name())
                            .collect();
                        let f_t0 = Instant::now();

                        let mut batch_ok = false;
                        if let Some(mod_imp) = resolve_replayed_prebuilt_module_import(
                            &worker_store,
                            canon_ref,
                            &canon_lf,
                        ) {
                            if let Some(fast_src) = splitter::build_fast_olean_shard_source(
                                src,
                                &mod_imp,
                                &uncached_names,
                            ) {
                                let mut fast_unavailable = true;
                                if let Some(z_url) = z_url_ref {
                                    let zreq = pack::CheckShardHttpRequest {
                                        decl: "__batch__".to_string(),
                                        shard_key: format!("dir_batch_{}_{}", pid, f_idx),
                                        shard_source: fast_src.clone(),
                                        interface_hash: String::new(),
                                        prefix_env_hash: String::new(),
                                        stmt_hash: String::new(),
                                        proof_hash: String::new(),
                                        toolchain: tc_ref.to_string(),
                                        lean_path: lp_ref.clone(),
                                        skip_cas_lock: true,
                                        allowed_axioms: Some(
                                            splitter::extra_allowed_axiom_patterns(),
                                        ),
                                        lean_args: file_lean_args.clone(),
                                        targets: uncached_names.iter().cloned().collect(),
                                        expected_kernel_type_hash: None,
                                    };
                                    match pack::try_zygote_url_check_shard_inner_with_inflight_detailed(
                                        z_url, &zreq, || {},
                                    ) {
                                        Ok(Some(_)) => {
                                            batch_ok = true;
                                            fast_unavailable = false;
                                        }
                                        Ok(None) => {}
                                        Err(_) => fast_unavailable = false,
                                    }
                                }
                                if !batch_ok && fast_unavailable {
                                    batch_ok = crate::zygote::run_audited_lean_shard_from_files(
                                        &worker_store,
                                        Path::new(lean_bin_ref),
                                        env_ref,
                                        Some(canon_ref),
                                        &crate::zygote::shard_origin_label(&[lf.as_path()]),
                                        &fast_src,
                                        &uncached_names,
                                        file_lean_args,
                                        Some(crate::zygote::remaining_timeout_ms(None, *t0)),
                                    )?
                                    .status
                                    .success();
                                }
                            }
                        }

                        if !batch_ok {
                            let coal_src =
                                splitter::build_coalesced_shard_source(src, &uncached_names);
                            if let Some(z_url) = z_url_ref {
                                let zreq = pack::CheckShardHttpRequest {
                                    decl: "__batch__".to_string(),
                                    shard_key: format!("dir_coal_{}_{}", pid, f_idx),
                                    shard_source: coal_src.clone(),
                                    interface_hash: String::new(),
                                    prefix_env_hash: String::new(),
                                    stmt_hash: String::new(),
                                    proof_hash: String::new(),
                                    toolchain: tc_ref.to_string(),
                                    lean_path: lp_ref.clone(),
                                    skip_cas_lock: true,
                                    allowed_axioms: Some(
                                        splitter::extra_allowed_axiom_patterns(),
                                    ),
                                    lean_args: file_lean_args.clone(),
                                    targets: uncached_names.iter().cloned().collect(),
                                    expected_kernel_type_hash: None,
                                };
                                match pack::try_zygote_url_check_shard_inner_with_inflight_detailed(
                                    z_url, &zreq, || {},
                                ) {
                                    Ok(Some(_)) => batch_ok = true,
                                    Ok(None) => {}
                                    Err(e) => {
                                        anyhow::bail!(
                                            "Directory check failed in {}:\n{}",
                                            lf.display(),
                                            e
                                        );
                                    }
                                }
                            }
                            if !batch_ok {
                                let out = crate::zygote::run_audited_lean_shard_from_files(
                                    &worker_store,
                                    Path::new(lean_bin_ref),
                                    env_ref,
                                    Some(canon_ref),
                                    &crate::zygote::shard_origin_label(&[lf.as_path()]),
                                    &coal_src,
                                    &uncached_names,
                                    file_lean_args,
                                    Some(crate::zygote::remaining_timeout_ms(None, *t0)),
                                )?;
                                if !out.status.success() {
                                    let stderr = String::from_utf8_lossy(&out.stderr);
                                    let stdout = String::from_utf8_lossy(&out.stdout);
                                    let combined = format!("{}\n{}", stdout, stderr);
                                    let hotspot_suffix =
                                        if crate::zygote::text_indicates_timeout_or_heartbeat(
                                            &combined,
                                        ) {
                                            crate::zygote::diagnose_hotspots_with_zygote_pool(
                                                &worker_store,
                                                tc_ref,
                                                lp_ref,
                                                env_ref,
                                                Path::new(lean_bin_ref),
                                                &coal_src,
                                                Some(&lf.to_string_lossy()),
                                                None,
                                                file_lean_args,
                                            )
                                            .map(|(th, sh)| {
                                                let fmt =
                                                    crate::zygote::format_hotspot_diagnostics(
                                                        &th, &sh,
                                                    );
                                                if fmt.is_empty() {
                                                    String::new()
                                                } else {
                                                    format!("\n{fmt}")
                                                }
                                            })
                                            .unwrap_or_default()
                                        } else {
                                            String::new()
                                        };
                                    anyhow::bail!(
                                        "Directory check failed in {}:\n{}{}",
                                        lf.display(),
                                        combined,
                                        hotspot_suffix
                                    );
                                }
                            }
                        }

                        let dur_ms = (f_t0.elapsed().as_millis() as i64
                            / (file_uncached.len() as i64).max(1))
                        .max(1);
                        let now = db::now_unix();
                        for (k, sh) in file_uncached {
                            // The same economy skip as the cross-file mint, on the SAME
                            // check (the key's marker): a degraded receipt's keys are
                            // unique to this one computation, so minting one only feeds
                            // the store gate's filter, and the store gate stays the
                            // enforcement either way.
                            if crate::lake_build::key_carries_degrade(k) {
                                continue;
                            }
                            let receipt = make_shard_receipt_bytes(
                                sh.decl_name(),
                                &sh.prefix_env_hash,
                                &sh.stmt_hash,
                                &sh.proof_hash,
                                now,
                            )?;
                            items.push((k.clone(), sh.decl_name().to_string(), receipt, dur_ms));
                        }
                    }
                    Ok(items)
                }));
            }
            handles
                .into_iter()
                .map(|h| {
                    h.join()
                        .unwrap_or_else(|_| Err(anyhow::anyhow!("Worker thread panicked")))
                })
                .collect()
        });

        let mut items = Vec::with_capacity(total_misses);
        for wr in worker_results {
            items.extend(wr?);
        }
        (items, "directory_coalesced_shards")
    };

    // The store's own answer to the batch, the flow `batch_publish_theorem_shards` runs:
    // `Staged` when its batch entrance kept any item and the commit then wrote it,
    // `NothingStaged` when it kept none (no item, or every key marked). The summary's stored
    // fact reads this answer, never the batch's size, since that publish answers `Ok` either
    // way.
    let batch_staged = !all_batch_items.is_empty()
        && match store.begin_inflight_publish_theorem_shards(toolchain, "trusted", &all_batch_items)? {
            db::InflightBegin::Staged => {
                store.commit_inflight_publish()?;
                true
            }
            db::InflightBegin::NothingStaged => false,
        };

    let elapsed_ms = t0.elapsed().as_millis();
    let combined_hits = total_hits + whole_hits;
    let combined_misses = total_misses + whole_misses;
    let mut out_json = serde_json::json!({
        "status": if dir_used_sorry { "verified_modulo_sorry" } else { "file_verified" },
        "mode": dir_verify_mode,
        "file": file.display().to_string(),
        "files_checked": dir_files.len(),
        "shard_hits": combined_hits,
        "shard_misses": combined_misses,
        "parallel_jobs": effective_jobs,
        "lake_env_cache_hit": env_cache_hit,
        "interface_hash": dir_interface_hash,
        "elapsed_ms": elapsed_ms
    });
    insert_allow_sorry_fields(&mut out_json, allow_sorry, dir_used_sorry, &dir_sorry_decls);
    kernel_prov.insert_json_fields(&mut out_json);
    // The persist-gate truth, from the facts both halves report: a marked key (read above,
    // off the keys the mint skips gate on) or a whole-file sub-run's own degrade skip reads
    // skipped, naming the first reason either carried; a remote verify whose read-back found
    // shards this lookup would not serve reads `partial`; a policy-gated file reads the
    // per-file (false, not_due) signature. Every other shard miss on this path was verified
    // into the batch the publish above took, or verified remotely and found served by the
    // read-back (the zero-miss case returned earlier), so the batch stored whenever the store
    // staged it or the read-back served any. The human line below says "NOT all persisted"
    // rather than "cached" on the note's shortfall; a policy-gated file alone keeps
    // "cached" (the shard batch stored all it owed) and is named on the re-verify line.
    let receipts = note_directory_receipts(
        &mut out_json,
        &whole_persistence,
        deferred_verified_files,
        ShardBatchFacts {
            degraded: any_degraded_key,
            reason: dir_degrade_reason,
            unmirrored: remote_unmirrored,
            stored: batch_staged || remote_served > 0,
        },
        file,
    );
    let policy_gated_unpersisted = receipts.policy_gated_unpersisted;
    let misses_word = receipts.misses_word();
    if emit_stdout {
        if json_output {
            println!("{}", serde_json::to_string_pretty(&out_json)?);
        } else if dir_used_sorry {
            println!(
                "[turbo-lean] VERIFIED MODULO SORRY {} files in {} ({} sorry decl(s): [{}], {} clean hits, {} clean misses {}, {} ms)",
                dir_files.len(),
                file.display(),
                dir_sorry_decls.len(),
                dir_sorry_decls.join(", "),
                combined_hits,
                total_misses,
                misses_word,
                elapsed_ms
            );
        } else {
            println!(
                "[turbo-lean] VERIFIED {} files in {} ({} hits, {} misses {}, {} ms)",
                dir_files.len(),
                file.display(),
                combined_hits,
                combined_misses,
                misses_word,
                elapsed_ms
            );
        }
        if !json_output && policy_gated_unpersisted > 0 {
            println!(
                "[turbo-lean] {policy_gated_unpersisted} file(s) re-verify every run (policy-gated / sorry)"
            );
        }
    }
    if !went_remote && !crate::zygote::daemon_disabled() {
        let ev = if !env_vars.is_empty() {
            env_vars
        } else if canon_dir.join(".lake/build/lib/lean").exists()
            || canon_dir.join(".lake/packages").is_dir()
        {
            let mut fast_ev = HashMap::new();
            fast_ev.insert(
                "LEAN_PATH".to_string(),
                resolve_remote_lean_path(canon_dir, None),
            );
            fast_ev
        } else {
            resolve_lake_env(store, canon_dir)
                .map(|(m, _)| m)
                .unwrap_or_default()
        };
        pack::warm_local_zygote_daemon_nonblocking(store, &ev);
    }
    crate::phase_timing::record_active_span_since("elaboration", elab_started);
    crate::phase_timing::record_active_phase("dependent_recheck", || {
        crate::lake_build::recheck_dependents_if_nonlocal_with_options(
            store,
            canon_dir,
            resolved_file,
            allow_sorry,
        )
    })?;
    Ok(out_json)
}
