use anyhow::{Context, Result};
use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::Path;
use std::time::Instant;

use crate::db::{self, SingleflightOutcome, TurboStore};
use crate::lake_build::{
    compute_imported_olean_interface_hashes, compute_shard_key_with_args,
    is_file_hash_verified_in_lake_build, is_file_verified_in_lake_build, resolve_lake_env,
    resolve_lean_bin, resolve_remote_lean_path, resolve_replayed_prebuilt_module_import,
};
use crate::pack;
use crate::splitter::{self, split_lean_source};

use super::diagnostics::{
    extract_mismatch_diagnostics, format_mismatch_diagnostics_summary, insert_allow_sorry_fields,
};
use super::identity::{confirm_file_decl_identities_with_budget, prewarm_local_check_zygote};
use super::single_decl::{
    maybe_append_hotspot_diagnostics_for_source, shard_text_contains_sorry_or_admit,
};
use super::{default_parallel_jobs, make_attested_shard_receipt_bytes};

/// A shard receipt held back until an `--emit-olean` run's engine verdict is in. Its two
/// keys: `engine_key`, computed under whichever digest-bearing engine keyed the run
/// (ConLeche or an alien engine), and `standard_key`, the same shard under the standard
/// kernel, which the publish uses instead when the engine run downgrades to it.
pub(super) struct DeferredShardPublish {
    pub engine_key: String,
    pub standard_key: String,
    pub decl_name: String,
    pub receipt: Vec<u8>,
    pub dur_ms: i64,
}

/// The miss part of the sharded modulo-sorry arm's two verified lines. Every miss verified,
/// in one of three classes: clean (with `clean_word`, their own stored or skipped outcome),
/// uncertified (passed only modulo sorry, with no sorry used, after a strict check that
/// never reached a verdict; never stored), and policy (any other modulo-sorry verify; never
/// stored by design). When only the clean class verified, the words stay short; otherwise
/// they count every miss and name each class that verified, so the total matches
/// `shard_misses`.
pub(super) fn sharded_miss_words(
    clean_verified: usize,
    uncertified_verified: usize,
    policy_verified: usize,
    clean_word: &str,
) -> String {
    if uncertified_verified == 0 && policy_verified == 0 {
        return format!("{clean_verified} misses {clean_word}");
    }
    let mut classes = vec![format!("{clean_verified} {clean_word}")];
    if uncertified_verified > 0 {
        classes.push(format!(
            "{uncertified_verified} verified, not certified (the strict check reached no verdict)"
        ));
    }
    if policy_verified > 0 {
        classes.push(format!("{policy_verified} verified, not stored (policy)"));
    }
    format!(
        "{} misses ({})",
        clean_verified + uncertified_verified + policy_verified,
        classes.join(", ")
    )
}

/// The word the sharded modulo-sorry arm's lines give its CLEAN verifies: the clean class's
/// own outcome, stored unless it was `withheld`, which the arm reads as its degrade binding
/// skipping the mint or its publish leaving a clean receipt the next run's lookup cannot
/// serve ([`publish_sharded_clean_receipts`]). With no clean verify there was nothing to
/// withhold, so the word stays "cached" under a degrade too.
pub(super) fn sharded_clean_word(withheld: bool, clean_verified: usize) -> &'static str {
    if withheld && clean_verified > 0 {
        "NOT persisted"
    } else {
        "cached"
    }
}

#[cfg(test)]
thread_local! {
    /// A cone text a test puts in place of the cone builder's for one decl `(decl, cone)`,
    /// standing for a cone the builder's heuristic got wrong.
    pub(super) static CONE_OVERRIDE_FOR_TESTS: std::cell::RefCell<Option<(String, String)>> =
        const { std::cell::RefCell::new(None) };
    /// How many times the override above stood in for the cone builder on this thread, so a
    /// test proves its override was read (an arm run on another thread never reads it).
    pub(super) static CONE_OVERRIDE_READS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// The cone a shard of a file that is not clean for certification is judged on
/// (`single_decl::build_cone_scoped_decl_audit_source`).
fn shard_cone_source(src: &str, shard: &splitter::TheoremShard) -> String {
    #[cfg(test)]
    {
        let over = CONE_OVERRIDE_FOR_TESTS.with(|o| {
            o.borrow()
                .as_ref()
                .filter(|(decl, _)| decl == shard.decl_name())
                .map(|(_, cone)| cone.clone())
        });
        if let Some(cone) = over {
            CONE_OVERRIDE_READS.with(|n| n.set(n.get() + 1));
            return cone;
        }
    }
    super::single_decl::build_cone_scoped_decl_audit_source(src, shard)
}

/// Whether a strict check ran without reaching a verdict: it crashed, timed out or failed
/// its import. A shard that then passes only modulo sorry, with no sorry used, was not
/// certified for an infrastructure reason, which is neither a policy nor a degrade.
pub(super) fn strict_reply_unfinished(reply: &crate::zygote::ZygoteEvalReply) -> bool {
    reply.crashed || reply.timed_out || !reply.import_ok
}

/// What the `--allow-sorry` file arm's strict check settled for one shard.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ShardStrict {
    /// It did not run: the shard's own text holds a sorry.
    NotRun,
    /// It passed: a certifiable shard is stored, since the check ran on the judged text.
    Passed,
    /// It refused for a sorry in the shard's closure: a sorry-caused refusal on either text
    /// (every reason a pinned sorry line, the cone being part of the closure), any refusal
    /// at its verdict on the shard's own text (the modulo run differs only in
    /// `--allow-sorry`), or a pass that reports a sorry (`ok` alone is not proof of no sorry).
    RefusedForSorry,
    /// No verdict on the shard's own text: the check crashed or failed its import, or it ran
    /// on the shard's cone and refused there for a reason that is not a sorry. The cone is a
    /// heuristic subset of the shard's text, and a dependency it missed fails to elaborate in
    /// it, which says nothing about the shard: the modulo run of the shard's own text
    /// decides, and the verify is never stored.
    NoVerdict,
    /// It timed out on the budget its first run was given (`shard_first_run_clock`): the check
    /// fails with the strict reply's errors, as the decl arm's does. A modulo run after it
    /// would start on a fresh budget, so the file would lose its time limit one shard at a
    /// time; no status run starts on a spent budget.
    TimedOut,
}

/// Whether the strict outcome ends the file's check: only a timeout does
/// (`ShardStrict::TimedOut`).
pub(super) fn shard_strict_fails_the_check(strict: ShardStrict) -> bool {
    strict == ShardStrict::TimedOut
}

/// The clock a shard's first run counts from (its strict check, or the modulo run of a shard
/// whose own text holds a sorry): the file's start, moved later by the time the follow-up
/// runs of earlier shards spent (`followup_spent`). Its budget is
/// `remaining_timeout_ms(None, clock)`.
///
/// The bound this keeps: under an explicit request timeout `T`, the first runs of all the
/// file's shards together take at most `T`, and in a directory check, which passes the
/// directory's start, the first runs of all its files' shards do (there an earlier file's
/// follow-ups still count against a later file's first runs, as they always did). A follow-up run (the
/// modulo run after a strict run, and the compiled-module audit after it) gets a budget of its
/// own (`single_decl::followup_run_budget_ms`), so the whole check can take up to `T` plus
/// `T` per shard that needed one; outer deadlines (an MCP request, a CI step) budget for that,
/// as for the decl arm's twice the timeout. A follow-up's time is never charged to a later
/// shard's first run: counted from the file's start alone, siblings' follow-ups would drain
/// the clock, and a later shard would start on `0`, a deadline already past. Counted from
/// the shard's own start, nothing would bound the file. Under the default budget each
/// request gets its own 90 s, capped by the Lean-phase total from its mark.
pub(super) fn shard_first_run_clock(file_start: Instant, followup_spent: std::time::Duration) -> Instant {
    file_start.checked_add(followup_spent).map_or_else(Instant::now, |clock| clock.min(Instant::now()))
}

/// The cause a strict timeout names, from how many shards the file checked before it, the
/// budget the strict check was given and the budget a request started at the same moment
/// would get (both read before the run, never after it). A shard given less than that full
/// budget ran on what the file's time limit left it, so a timeout there is the limit's,
/// however close to the deadline the worker answered; only a shard given the full budget
/// timed out on its own.
pub(super) fn shard_strict_timeout_cause(shards_done: usize, given_ms: u64, full_ms: u64) -> String {
    if given_ms == 0 {
        format!("file time limit exhausted after {shards_done} shards")
    } else if given_ms < full_ms {
        format!(
            "the file time limit left the strict check {given_ms} ms of a {full_ms} ms request after {shards_done} shards"
        )
    } else {
        "the strict check timed out on its own budget".to_string()
    }
}

/// The file arm's strict outcome, from the decl arm's one reading of a strict reply
/// (`single_decl::strict_outcome_of_reply`; `None` when the check did not run) and whether
/// the check ran on the shard's cone, so the two entrances read a reply the same way. A
/// refusal on the cone for a reason that is not a sorry is no verdict on the shard; on the
/// shard's own text it is sorry in the closure; a timeout on either fails the check. Pinned by
/// `allow_sorry_file_arm_decision_table`.
pub(super) fn shard_strict_outcome(
    strict: Option<super::single_decl::StrictOutcome>,
    on_cone: bool,
) -> ShardStrict {
    use super::single_decl::StrictOutcome as O;
    match strict {
        None | Some(O::NotRunOwnSorry) => ShardStrict::NotRun,
        Some(O::Passed) => ShardStrict::Passed,
        Some(O::RefusedForSorry) => ShardStrict::RefusedForSorry,
        Some(O::TimedOut) => ShardStrict::TimedOut,
        Some(O::Unfinished) => ShardStrict::NoVerdict,
        Some(O::RefusedOther) if on_cone => ShardStrict::NoVerdict,
        Some(O::RefusedOther) => ShardStrict::RefusedForSorry,
    }
}

/// Whether the shard's modulo run gets a budget of its own: it does after any strict run.
pub(super) fn shard_modulo_on_own_budget(strict: ShardStrict) -> bool {
    strict != ShardStrict::NotRun
}

/// The clock and budget of the shard's modulo run. After a strict run it is a follow-up, on a
/// budget of its own started now (`single_decl::followup_run_budget_ms`). With no strict run
/// (the shard's own text holds a sorry) it is the shard's first run, on the file's first-run
/// clock (`shard_first_run_clock`), never on what siblings' follow-ups drained. The
/// compiled-module audit that stands in for a failed modulo run spends what is left of the
/// returned clock.
pub(super) fn shard_modulo_clock_and_budget(strict: ShardStrict, first_run_clock: Instant) -> (Instant, u64) {
    if shard_modulo_on_own_budget(strict) {
        (Instant::now(), super::single_decl::followup_run_budget_ms())
    } else {
        (first_run_clock, crate::zygote::remaining_timeout_ms(None, first_run_clock))
    }
}

/// Fold one shard's sorry holders into the file's list, without repeats: what the run of
/// record (the modulo run or the audit) named, and, when the shard's sorry is known, what a
/// strict refusal for sorry named (`single_decl::strict_sorry_holders`) and the shard itself,
/// which uses the sorry. The decl arm names the same holders
/// (`single_decl::allow_sorry_sorry_holders`), so a holder named under `check --decl` is named
/// under a check of the file too.
pub(super) fn fold_shard_sorry_holders(
    file_list: &mut Vec<String>,
    shard_name: &str,
    sorry_known: bool,
    strict_named: &[String],
    run_named: Vec<String>,
) {
    let mut add = |name: String| {
        if !file_list.contains(&name) {
            file_list.push(name);
        }
    };
    for name in run_named {
        add(name);
    }
    if sorry_known {
        for name in strict_named {
            add(name.clone());
        }
        add(shard_name.to_string());
    }
}

/// Where the file arm counts a shard whose modulo-sorry run passed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ShardModuloClass {
    /// A sorry is known (the shard's text holds one, the strict check refused for a sorry in
    /// its closure, or the modulo reply names one): policy, with the sorry attributed.
    PolicySorry,
    /// No sorry is known and no check reached a verdict on the shard: never stored.
    Uncertified,
    /// No sorry is known, outside the predicate: a verdict would certify nothing anyway.
    Policy,
}

/// Whether the compiled-module audit that stands in for a failed modulo import runs its
/// certifying pass first. Only a certifiable shard of a clean file with no verdict yet does:
/// a shard whose own text holds a sorry, or whose strict check refused for a sorry in its
/// closure, has its answer, and a shard certifiable only on its cone would be certified on a text the
/// predicate never judged (the audit compiles the shard's own text and exempts its prefix
/// stubs). Pinned by `allow_sorry_file_arm_decision_table`.
pub(super) fn shard_audit_certifies(strict: ShardStrict, certifiable: bool, strict_on_cone: bool) -> bool {
    certifiable && !strict_on_cone && !matches!(strict, ShardStrict::NotRun | ShardStrict::RefusedForSorry)
}

/// Where the file arm counts a shard the compiled-module audit verified.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ShardAuditClass {
    /// A certifying audit certified a certifiable shard with no sorry known: stored.
    Clean,
    /// No sorry is known, and no certifying verdict: never stored.
    Uncertified,
    /// No sorry is known, outside the predicate: never stored.
    Policy,
    /// A sorry is known (the shard's text, a strict refusal for a sorry in its closure, a
    /// certifying refusal, or the audit's report): policy, with the sorry attributed.
    PolicySorry,
}

/// The audit route's class, from the strict outcome, the predicate and the audit's report.
/// A strict refusal reached before the failed import stays sorry in the closure whatever
/// the audit reports. Pinned by `allow_sorry_file_arm_decision_table`.
pub(super) fn shard_audit_class(
    strict: ShardStrict,
    certifiable: bool,
    certification: crate::zygote::AuditCertification,
    audit_sorry: bool,
    audit_certifies: bool,
) -> ShardAuditClass {
    if audit_sorry
        || certification == crate::zygote::AuditCertification::Refused
        || matches!(strict, ShardStrict::NotRun | ShardStrict::RefusedForSorry)
    {
        ShardAuditClass::PolicySorry
    } else if !certifiable {
        ShardAuditClass::Policy
    } else if audit_certifies {
        ShardAuditClass::Clean
    } else {
        ShardAuditClass::Uncertified
    }
}

/// The class of a shard whose modulo run passed, from the strict outcome, the predicate and
/// whether the modulo reply named a sorry. Pinned by `allow_sorry_file_arm_decision_table`.
pub(super) fn shard_modulo_pass_class(
    strict: ShardStrict,
    certifiable: bool,
    modulo_named_sorry: bool,
) -> ShardModuloClass {
    debug_assert!(strict != ShardStrict::Passed, "a strict pass is the answer; no modulo run follows it");
    if modulo_named_sorry || matches!(strict, ShardStrict::NotRun | ShardStrict::RefusedForSorry) {
        ShardModuloClass::PolicySorry
    } else if certifiable {
        ShardModuloClass::Uncertified
    } else {
        ShardModuloClass::Policy
    }
}

/// The parallel arm's mint of everything it verified, and the stored answer its summary
/// gives. The arm runs only with misses, so it owes the store a receipt for each verify.
/// `publishable` (empty under a degrade) goes into the caller's deferral when it holds one,
/// which publishes it after the kernel verdict, else out as one batch publish. Each receipt
/// carries the kernel type hash the single-file lookup expects for its key, and that lookup
/// serves a row only under the hash it reads from `attested_kths`. A receipt minted with no
/// such hash is verified and handed on but never served on the next run, so it turns the
/// gate's `stored` into `partial` ([`super::receipts_outcome_after_publish`]). It is still
/// published, or deferred, as before: only the stored answer changes.
pub(super) fn publish_parallel_verified(
    store: &mut TurboStore,
    toolchain: &str,
    file_lean_args: &[String],
    attested_kths: &HashMap<String, String>,
    publishable: Vec<(String, &splitter::TheoremShard, i64)>,
    deferral: Option<&mut Vec<DeferredShardPublish>>,
    degraded: bool,
) -> Result<(bool, super::ReceiptsPersistence)> {
    let now = db::now_unix();
    let mut left_unpublished = false;
    if let Some(deferred) = deferral {
        for (shard_key, shard, shard_dur_ms) in publishable {
            // The caller publishes the deferral after its kernel verdict, so there is no row
            // to read back yet; a shard the lookup has no hash for can never be served,
            // whatever the caller writes.
            left_unpublished |= !attested_kths.contains_key(&shard_key);
            let receipt = make_attested_shard_receipt_bytes(
                shard.decl_name(),
                &shard.prefix_env_hash,
                &shard.stmt_hash,
                &shard.proof_hash,
                now,
                attested_kths.get(&shard_key).map(String::as_str),
            )?;
            let standard_key = compute_shard_key_with_args(toolchain, shard, file_lean_args, None);
            deferred.push(DeferredShardPublish {
                engine_key: shard_key,
                standard_key,
                decl_name: shard.decl_name().to_string(),
                receipt,
                dur_ms: shard_dur_ms,
            });
        }
    } else {
        let mut batch_items = Vec::with_capacity(publishable.len());
        for (shard_key, shard, shard_dur_ms) in publishable {
            // The batch entrance drops only degrade-marked keys, and a degraded split hands
            // nothing here, so every item lands or the publish fails; the one the lookup
            // still cannot serve is an item it has no hash for.
            left_unpublished |= !attested_kths.contains_key(&shard_key);
            let receipt = make_attested_shard_receipt_bytes(
                shard.decl_name(),
                &shard.prefix_env_hash,
                &shard.stmt_hash,
                &shard.proof_hash,
                now,
                attested_kths.get(&shard_key).map(String::as_str),
            )?;
            batch_items.push((
                shard_key,
                shard.decl_name().to_string(),
                receipt,
                shard_dur_ms,
            ));
        }
        store.batch_publish_theorem_shards(toolchain, "trusted", &batch_items)?;
    }
    Ok(super::receipts_outcome_after_publish(true, true, degraded, left_unpublished))
}

/// The sharded modulo-sorry arm's publish of its clean receipts (none under a degrade, which
/// mints none) as one batch. Returns whether one of them is a receipt the next run's lookup
/// cannot serve: that lookup serves a row only under the kernel type hash it reads from
/// `attested_kths`, so a receipt minted for a key with no entry there is published but never
/// served. The batch entrance drops only degrade-marked keys, so every other receipt lands or
/// the publish fails.
pub(super) fn publish_sharded_clean_receipts(
    store: &mut TurboStore,
    toolchain: &str,
    clean_batch_items: &[(String, String, Vec<u8>, i64)],
    attested_kths: &HashMap<String, String>,
) -> Result<bool> {
    let left_unpublished = clean_batch_items
        .iter()
        .any(|(shard_key, ..)| !attested_kths.contains_key(shard_key));
    if !clean_batch_items.is_empty() {
        store.batch_publish_theorem_shards(toolchain, "trusted", clean_batch_items)?;
    }
    Ok(left_unpublished)
}

/// The sharded modulo-sorry arm's stored answer: the three-class rule
/// ([`super::receipts_outcome_by_classes`]), whose `stored` reading (the clean class alone,
/// on a healthy env) is decided by the after-publish rule
/// ([`super::receipts_outcome_after_publish`]), so a clean receipt the next run's lookup
/// cannot serve (`left_unpublished`) turns it into `partial`. Every other state already
/// claims no store, and stands.
pub(super) fn sharded_receipts_outcome(
    clean_verified: usize,
    uncertified_verified: usize,
    policy_verified: usize,
    degraded: bool,
    left_unpublished: bool,
) -> (bool, super::ReceiptsPersistence) {
    match super::receipts_outcome_by_classes(
        clean_verified > 0,
        uncertified_verified > 0,
        policy_verified > 0,
        degraded,
    ) {
        (true, super::ReceiptsPersistence::Stored) => {
            super::receipts_outcome_after_publish(true, true, degraded, left_unpublished)
        }
        outcome => outcome,
    }
}

/// The whole-file arm's stored answer, over the two classes its uncached shards fall into:
/// `keyed_owed`, a verify of a shard the lookup has a kernel type hash for, which the arm
/// stores when the file is strictly clean, and `hashless_owed`, a verify of a shard it has
/// none for (a file neither eligible for sharding nor in ambiguous scope), which no run of
/// this arm can serve, so it is never stored: a policy class on any env, like a hygiene
/// deferral. Over keyed verifies alone this is [`super::receipts_outcome_after_publish`] (a
/// keyed publish that left no row the lookup serves turns `stored` into `partial`), so a
/// file with hashes reads as it did; a hashless verify reads (false, not_due), which a
/// directory counts as policy-gated, never as a shortfall, and which a degrade does not
/// turn into a skip (nothing it blocked would have been stored).
pub(super) fn whole_file_receipts_outcome(
    keyed_owed: bool,
    hashless_owed: bool,
    hygiene_strictly_clean: bool,
    degraded: bool,
    left_unpublished: bool,
) -> (bool, super::ReceiptsPersistence) {
    let owed = keyed_owed || hashless_owed;
    match super::receipts_outcome_by_class(
        keyed_owed && hygiene_strictly_clean,
        hashless_owed || (owed && !hygiene_strictly_clean),
        degraded,
    ) {
        (true, super::ReceiptsPersistence::Stored) if left_unpublished => {
            (false, super::ReceiptsPersistence::Partial)
        }
        outcome => outcome,
    }
}

/// Gate the whole-file fresh read's compare on the cached and fresh DEGRADE STATES
/// AGREEING. The relaxed arm (dep-independent fields only) is legal ONLY when the CACHED
/// split was degraded too: the shard-publish gate keys on `split.deps_degraded()`, so a
/// fresh-degraded read over a healthy cached split would skip the interface and
/// prefix-env compares and then publish under the old split's unmarked healthy keys —
/// receipts minted for a prefix this source may no longer have. The mismatch bails in
/// BOTH directions, naming each side, so a healthy fresh read over a degraded cached
/// split names the degrade instead of blaming the source.
pub(super) fn ensure_fresh_read_degrade_states_agree(
    file: &Path,
    cached_degraded: bool,
    fresh_reason: Option<&str>,
) -> Result<()> {
    if fresh_reason.is_some() != cached_degraded {
        anyhow::bail!(
            "[TurboLean.KernelGate] source `{}` cannot be re-verified against its cached split: the olean search dirs {} when the split was cached but {} on this read; re-run once the environment is stable",
            file.display(),
            if cached_degraded { "did not resolve" } else { "resolved" },
            match fresh_reason {
                Some(r) => format!("do not resolve now ({r})"),
                None => "resolve now".to_string(),
            },
        );
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
pub(super) fn check_single_file(
    store: &mut TurboStore,
    db_warm_on_open: bool,
    json_output: bool,
    emit_stdout: bool,
    kernel_prov: &crate::kernel::KernelProvenance,
    t0: &Instant,
    file: &Path,
    resolved_file: &Path,
    canon_resolved_initial: &Path,
    canon_dir: &Path,
    toolchain: &str,
    src: &mut String,
    cached_file_blake3: Option<&str>,
    split: &splitter::SplitResult,
    _single_split_hits: usize,
    jobs: Option<usize>,
    _parallel_shards: bool,
    remote_http: Option<&str>,
    allow_sorry: bool,
    mut defer_shard_publish: Option<&mut Vec<DeferredShardPublish>>,
    target: Option<&str>,
) -> Result<serde_json::Value> {
    let mut resolved;
    let full_digest;
    let mut cached_file_blake3 = cached_file_blake3;
    let mut original_ids = None;
    let split = if split.has_ambiguous_scope {
        *src = fs::read_to_string(resolved_file)?;
        full_digest = blake3::hash(src.as_bytes()).to_hex().to_string();
        cached_file_blake3 = Some(&full_digest);
        let deps = compute_imported_olean_interface_hashes(src, canon_dir, None);
        resolved = split_lean_source(src, &deps);
        anyhow::ensure!(resolved.has_ambiguous_scope && (resolved.hygiene.is_clean_or_deferred_to_kernel_gate()
            || (allow_sorry && resolved.hygiene.is_clean_modulo_sorry())),
            "Ambiguous scope requires a complete, certifiable original file");
        original_ids = Some(super::identity::resolve_scope_identities(
            src, &mut resolved.shards, canon_dir, resolved_file, false, allow_sorry, &[], Some(*t0),
        )?);
        &resolved
    } else {
        split
    };
    let target_index = target.map(|name| -> Result<usize> {
        splitter::find_decl_shard_index(&split.shards, name)?
            .with_context(|| format!("Declaration {name} not found in {}", file.display()))
    }).transpose()?;
    // The fallback always audits the complete source, even for --decl.
    let cas_lookup_started = Instant::now();
    let file_lean_args = crate::module_builder::try_resolve_lean_args_for_path(
        canon_dir,
        Some(canon_resolved_initial),
    )?;
    let kernel_audit_digest = kernel_prov.shard_cache_digest();
    let file_shard_keys: Vec<String> = split
        .shards
        .iter()
        .map(|shard| {
            compute_shard_key_with_args(
                toolchain,
                shard,
                &file_lean_args,
                kernel_audit_digest.as_deref(),
            )
        })
        .collect();
    let report_target = |out: &mut serde_json::Value, cached: bool| {
        if let Some(i) = target_index {
            if out["used_sorry"] != true {
                out["status"] = if cached { "theorem_cache_hit" } else { "theorem_verified" }.into();
            }
            out["decl"] = split.shards[i].decl_name().into();
            out["shard_key"] = file_shard_keys[i].clone().into();
            out["total_shards_in_file"] = split.shards.len().into();
            out["fast_olean_import"] = false.into();
        }
    };
    let client_attested_keys: Vec<String> = file_shard_keys
        .iter()
        .map(|k| pack::client_attested_receipt_key(k))
        .collect();
    let cached_map = if db_warm_on_open {
        let mut lookup_keys = Vec::with_capacity(file_shard_keys.len() * 2);
        lookup_keys.extend(file_shard_keys.iter().cloned());
        lookup_keys.extend(client_attested_keys.iter().cloned());
        store.batch_get_theorem_shards_readonly(&lookup_keys, "trusted")?
    } else {
        HashMap::new()
    };
    crate::phase_timing::record_active_span_since("cas_lookup", cas_lookup_started);

    let mut hits = 0usize;
    let mut uncached_shards = Vec::new();
    let mut attested_kths: HashMap<String, String> = HashMap::new();
    let hygiene_deferrable = split.hygiene.is_clean_or_deferred_to_kernel_gate();
    let hygiene_ok_for_split = if allow_sorry {
        split.hygiene.is_clean_modulo_sorry() || hygiene_deferrable
    } else {
        hygiene_deferrable
    };
    let original_types: Vec<_> = original_ids.iter().flatten()
        .map(|id| (id.decl_name.clone(), id.kernel_type_hash.clone())).collect();
    if let Some(ids) = original_ids {
        for (k, id) in file_shard_keys.iter().zip(ids) {
            attested_kths.insert(k.clone(), id.kernel_type_hash);
        }
    } else if split.eligible_for_sharding && hygiene_ok_for_split && !split.shards.is_empty() {
        if src.is_empty() {
            *src = fs::read_to_string(resolved_file)
                .with_context(|| format!("Failed to read {}", resolved_file.display()))?;
        }
        let shard_refs: Vec<&splitter::TheoremShard> = split.shards.iter().collect();
        let attested = confirm_file_decl_identities_with_budget(
            src,
            &shard_refs,
            canon_dir,
            resolved_file,
            false,
            Some(*t0),
        )?;
        for (idx, att) in attested.into_iter().enumerate() {
            attested_kths.insert(file_shard_keys[idx].clone(), att.kernel_type_hash);
        }
    }
    let cas_verify_started = Instant::now();
    let hygiene_strictly_clean = split.hygiene.is_clean_for_certification();
    // The decl arm's one certifiability predicate (`single_decl::decl_certifiable`), applied
    // per shard: the gate a receipt is served under and the gate a verify is stored under. A
    // shard whose cone holds an in-file `:= sorry` decl passes the strict check with that
    // decl exempt as a host stub, so its pass certifies nothing. A shard of a file that is
    // not clean is certifiable only when the source is at hand to build its cone from, and
    // then the cone it is judged on comes back with the answer: that cone is the text its
    // strict check certifies (see `shard_strict_outcome`).
    let shard_certification = |shard: &splitter::TheoremShard, src: &str| -> (bool, Option<String>) {
        if hygiene_strictly_clean {
            return (true, None);
        }
        if src.is_empty() {
            return (false, None);
        }
        let cone = shard_cone_source(src, shard);
        (super::single_decl::decl_certifiable(&split.hygiene, &cone), Some(cone))
    };
    let shard_certifiable = |shard: &splitter::TheoremShard, src: &str| shard_certification(shard, src).0;
    for (idx, shard) in split.shards.iter().enumerate() {
        let shard_key = file_shard_keys[idx].clone();
        let client_att_key = &client_attested_keys[idx];
        let raw_present = cached_map.contains_key(&shard_key);
        let client_att_present = cached_map.contains_key(client_att_key);
        let hygiene_ok_for_hit = if allow_sorry {
            shard_certifiable(shard, src)
        } else {
            hygiene_strictly_clean
        };
        let kth_opt = attested_kths.get(&shard_key);
        let raw_attested = hygiene_ok_for_hit
            && raw_present
            && kth_opt.is_some_and(|kth| {
                store.has_attested_decl_receipt(&shard_key, "trusted", shard.decl_name(), kth)
            });
        let client_attested = hygiene_strictly_clean
            && !allow_sorry
            && client_att_present
            && kth_opt.is_some_and(|kth| {
                store.has_attested_decl_receipt(client_att_key, "trusted", shard.decl_name(), kth)
            });
        // A row under a key this lookup has no kernel type hash for is one this arm can
        // neither serve nor replace (it publishes nothing for such a key, see the whole-file
        // publish below), while the decl arm serves it under the hash it computes itself, so
        // the eviction is kept for the keys this arm re-publishes.
        if raw_present && !raw_attested && kth_opt.is_some() {
            store.invalidate_action_for_reattestation(&shard_key)?;
        }
        if !allow_sorry && client_att_present && !client_attested {
            store.invalidate_action_for_reattestation(client_att_key)?;
        }
        if raw_attested || client_attested {
            hits += 1;
        } else {
            uncached_shards.push((shard_key, shard));
        }
    }
    crate::phase_timing::record_active_span_since("cas_lookup", cas_verify_started);
    let misses = uncached_shards.len();

    if allow_sorry && (split.hygiene.is_clean_modulo_sorry() || !hygiene_deferrable) {
        if !split.hygiene.is_clean_modulo_sorry() {
            let items = split.hygiene.disallowed_items_modulo_sorry();
            anyhow::bail!(
                "Soundness hygiene violation in {}: {}",
                file.display(),
                super::single_decl::not_certifiable_items_text(&items)
            );
        }
        if !split.has_ambiguous_scope && misses == 0 && split.hygiene.is_clean_for_certification() && !split.shards.is_empty() {
            let elapsed_ms = t0.elapsed().as_millis() as i64;
            let mut out_json = serde_json::json!({
                "status": "all_shards_cached",
                "allow_sorry": true,
                "used_sorry": false,
                "sorry_count": 0,
                "sorry_decls": [],
                "file": file.display().to_string(),
                "shard_hits": hits,
                "shard_misses": 0,
                "interface_hash": split.interface_hash,
                "elapsed_ms": elapsed_ms
            });
            kernel_prov.insert_json_fields(&mut out_json);
            // Every shard hit: nothing was owed the store.
            super::note_receipts_persisted(
                &mut out_json,
                true,
                super::ReceiptsPersistence::NotDue,
                None,
                file,
            );
            if emit_stdout {
                if json_output {
                    println!("{}", serde_json::to_string_pretty(&out_json)?);
                } else {
                    println!(
                        "[turbo-lean] ALL {} THEOREM SHARDS CACHED in {} (interface_hash={}.., {} ms)",
                        hits,
                        file.display(),
                        &split.interface_hash[..12],
                        elapsed_ms
                    );
                }
            }
            return Ok(out_json);
        }
        if src.is_empty() {
            *src = fs::read_to_string(resolved_file)
                .with_context(|| format!("Failed to read {}", resolved_file.display()))?;
        }
        let (env_vars, env_cache_hit) = resolve_lake_env(store, canon_dir)?;
        let lean_bin = resolve_lean_bin(canon_dir)?;
        let t0 = &prewarm_local_check_zygote(store, canon_dir, toolchain, t0)?;
        let elab_started = Instant::now();
        let local_lean_path = resolve_remote_lean_path(canon_dir, Some(&env_vars));
        let orig_display = file.display().to_string();
        let mut file_used_sorry = split.hygiene.has_sorry;
        let mut file_sorry_decls: Vec<String> = Vec::new();
        let mut clean_batch_items: Vec<(String, String, Vec<u8>, i64)> = Vec::new();

        if split.eligible_for_sharding && !split.shards.is_empty() {
            let now = db::now_unix();
            // This arm's ONE degrade binding: the mint gates below and the summary both
            // read it. A degraded split's marked keys would be filtered at the store's
            // batch entrance, so no receipt is even built for one; `clean_verified`
            // counts the clean verifies either way, which is what the run OWED.
            let degraded = super::split_keys_degraded(
                split.deps_degraded(),
                uncached_shards.iter().map(|(k, _)| k.as_str()),
            );
            // Each class is counted where its verify is decided, never as a remainder, so a
            // verify no site classed fails the sum check below instead of reading as policy.
            let mut clean_verified = 0usize;
            let mut uncertified_verified = 0usize;
            let mut policy_verified = 0usize;
            // The time follow-up runs have spent, which no later shard's first run is charged
            // for (`shard_first_run_clock`).
            let mut followup_spent = std::time::Duration::ZERO;
            for (shard_key, shard) in &uncached_shards {
                let shard_has_sorry = shard_text_contains_sorry_or_admit(shard);
                let (certifiable, judged_cone) = shard_certification(shard, src);
                let rooted_target = shard.rooted_name();
                let single_set = HashSet::from([rooted_target.clone()]);
                let shard_src_owned = if shard.shard_source.is_empty() {
                    splitter::build_coalesced_shard_source(src, &single_set)
                } else {
                    shard.shard_source.clone()
                };
                // The text the strict check certifies is the text the predicate judged. The
                // shard's own text stubs every earlier theorem as `:= sorry`, and the worker
                // exempts those stubs, so a pass there says nothing about an in-file
                // `:= sorry` lemma; only the cone keeps one out, and the cone is a heuristic.
                // So a shard that is certifiable on its cone runs its strict check on that
                // cone, as the decl arm does: a dependency the cone missed fails to elaborate
                // there instead of passing. A clean file's shards, and shards outside the
                // predicate (whose pass certifies nothing), keep the shard's own text.
                let strict_on_cone = certifiable && judged_cone.is_some();
                let strict_src: &str = match &judged_cone {
                    Some(cone) if strict_on_cone => cone,
                    _ => &shard_src_owned,
                };
                let expected_pair: Vec<(String, String)> = attested_kths
                    .get(shard_key)
                    .map(|k| vec![(shard.decl_name().to_string(), k.clone())])
                    .unwrap_or_default();
                let shard_t0 = Instant::now();
                let first_run_clock = shard_first_run_clock(*t0, followup_spent);
                let targets_vec = vec![rooted_target.clone()];
                // What the strict check settled (`shard_strict_outcome`); it did not run for a
                // shard whose own text holds a sorry.
                let mut strict = ShardStrict::NotRun;
                // The sorry holders a strict refusal for sorry named, kept as the decl arm keeps
                // them (`single_decl::strict_sorry_holders`), so both entrances attribute alike.
                let mut strict_named: Vec<String> = Vec::new();

                if !shard_has_sorry {
                    // The budget given and the full request budget, both read before the run,
                    // so the timeout's cause is never guessed from the clock after it.
                    let strict_budget_ms = crate::zygote::remaining_timeout_ms(None, first_run_clock);
                    let full_budget_ms = crate::zygote::remaining_timeout_ms(None, Instant::now());
                    // Try strict verification first so clean sibling shards with `0 sorryAx`
                    // in their kernel closure can be certified and cached in `TheoremProofCAS`.
                    let strict_reply = crate::zygote::eval_with_zygote_pool_for_targets(
                        store,
                        toolchain,
                        &local_lean_path,
                        &env_vars,
                        Path::new(&lean_bin),
                        strict_src,
                        &targets_vec,
                        Some(strict_budget_ms),
                        &file_lean_args,
                    )?;
                    let c_abi_sound = unsafe {
                        crate::splitter::turbo_spec_is_sound_decl_summary(
                            0,
                            0,
                            0,
                            if strict_reply.ok { 0 } else { 1 },
                        ) != 0
                    };
                    let strict_passed = strict_reply.import_ok
                        && strict_reply.ok
                        && !strict_reply.crashed
                        && !strict_reply.timed_out
                        && c_abi_sound;
                    let decl_reading = super::single_decl::strict_outcome_of_reply(&strict_reply, strict_passed);
                    strict = shard_strict_outcome(Some(decl_reading), strict_on_cone);
                    strict_named = super::single_decl::strict_sorry_holders(decl_reading, Some(&strict_reply));
                    if shard_strict_fails_the_check(strict) {
                        let raw_err = strict_reply
                            .errors
                            .join("\n")
                            .replace("<zygote-decl>", &orig_display)
                            .replace("<zygote-shard>", &orig_display);
                        let h_fmt = crate::zygote::format_hotspot_diagnostics(
                            &strict_reply.timeout_hotspots,
                            &strict_reply.simp_hotspots,
                        );
                        let h_suffix = if h_fmt.is_empty() {
                            String::new()
                        } else {
                            format!("\n{h_fmt}")
                        };
                        let cause = shard_strict_timeout_cause(
                            clean_verified + uncertified_verified + policy_verified,
                            strict_budget_ms,
                            full_budget_ms,
                        );
                        anyhow::bail!(
                            "Check failed for `{}` in {} (lines {}..={}): {cause}\n{}{}",
                            shard.decl_name(),
                            orig_display,
                            shard.start_line,
                            shard.end_line,
                            raw_err,
                            h_suffix
                        );
                    }
                    if strict == ShardStrict::Passed {
                        if !expected_pair.is_empty() {
                            crate::zygote::verify_attested_decl_types(
                                &strict_reply.decl_types,
                                &expected_pair,
                            )?;
                        }
                        if !certifiable {
                            // A strict pass outside the predicate certifies nothing: never
                            // stored, and no sorry is known, so none is attributed.
                            policy_verified += 1;
                            continue;
                        }
                        clean_verified += 1;
                        if !degraded {
                            let shard_dur_ms = (shard_t0.elapsed().as_millis() as i64).max(1);
                            let receipt = make_attested_shard_receipt_bytes(
                                shard.decl_name(),
                                &shard.prefix_env_hash,
                                &shard.stmt_hash,
                                &shard.proof_hash,
                                now,
                                attested_kths.get(shard_key).map(String::as_str),
                            )?;
                            clean_batch_items.push((
                                shard_key.clone(),
                                shard.decl_name().to_string(),
                                receipt,
                                shard_dur_ms,
                            ));
                        }
                        continue;
                    }
                }

                // Modulo-sorry check for sorry-bearing shards or clean-text shards that depend
                // on an upstream `sorry`-bearing helper definition, always on the shard's own
                // text. Never cached in CAS! A modulo run that follows a strict run gets a
                // budget of its own (`single_decl::followup_run_budget_ms`), whatever ended the
                // strict run (a refusal, a crash, a failed import, or a refusal of the cone
                // check): a run given only what the strict run left would time out on a spent
                // budget. A shard whose own text holds a sorry ran no strict check, so this is its
                // first run, on the file's first-run clock. The compiled-module audit below
                // spends what is left of the modulo run's clock (`shard_modulo_clock_and_budget`),
                // and a follow-up's whole time is noted at the end of the shard.
                let (modulo_clock, modulo_budget_ms) = shard_modulo_clock_and_budget(strict, first_run_clock);
                let mut shard_verified_modulo = false;
                let mod_reply = crate::zygote::eval_with_zygote_pool_for_targets_modulo_sorry(
                    store,
                    toolchain,
                    &local_lean_path,
                    &env_vars,
                    Path::new(&lean_bin),
                    &shard_src_owned,
                    &targets_vec,
                    Some(modulo_budget_ms),
                    &file_lean_args,
                    true,
                )?;
                let c_abi_sound = unsafe {
                    crate::splitter::turbo_spec_is_sound_decl_summary(
                        0,
                        0,
                        0,
                        if mod_reply.ok { 0 } else { 1 },
                    ) != 0
                };
                if mod_reply.import_ok
                    && mod_reply.ok
                    && !mod_reply.crashed
                    && !mod_reply.timed_out
                    && c_abi_sound
                {
                    if !expected_pair.is_empty() {
                        crate::zygote::verify_attested_decl_types(
                            &mod_reply.decl_types,
                            &expected_pair,
                        )?;
                    }
                    shard_verified_modulo = true;
                    let class = shard_modulo_pass_class(
                        strict,
                        certifiable,
                        mod_reply.used_sorry || !mod_reply.sorry_decls.is_empty(),
                    );
                    let this_used_sorry = class == ShardModuloClass::PolicySorry;
                    file_used_sorry |= this_used_sorry;
                    if class == ShardModuloClass::Uncertified {
                        uncertified_verified += 1;
                    } else {
                        policy_verified += 1;
                    }
                    fold_shard_sorry_holders(
                        &mut file_sorry_decls,
                        shard.decl_name(),
                        this_used_sorry,
                        &strict_named,
                        mod_reply.sorry_decls,
                    );
                } else if mod_reply.crashed || mod_reply.timed_out || mod_reply.import_ok {
                    let raw_err = mod_reply
                        .errors
                        .join("\n")
                        .replace("<zygote-decl>", &orig_display)
                        .replace("<zygote-shard>", &orig_display);
                    let m_diags = extract_mismatch_diagnostics(&raw_err);
                    let m_suffix = format_mismatch_diagnostics_summary(&m_diags);
                    let h_fmt = crate::zygote::format_hotspot_diagnostics(
                        &mod_reply.timeout_hotspots,
                        &mod_reply.simp_hotspots,
                    );
                    let h_suffix = if h_fmt.is_empty() {
                        String::new()
                    } else {
                        format!("\n{h_fmt}")
                    };
                    anyhow::bail!(
                        "Check failed for `{}` in {} (lines {}..={}):\n{}{}{}",
                        shard.decl_name(),
                        orig_display,
                        shard.start_line,
                        shard.end_line,
                        raw_err,
                        m_suffix,
                        h_suffix
                    );
                }

                if !shard_verified_modulo {
                    // A certifiable shard of a clean file, with no sorry in its text, runs the
                    // certifying audit first (no `--allow-sorry`) and the diagnostic audit of the
                    // same compiled module only when that does not pass; only a certifying pass
                    // may back a receipt. Any other shard takes the one diagnostic audit: that
                    // includes a shard certifiable only on its cone, because the audit compiles
                    // the shard's own text, whose prefix stubs it exempts too, so a certifying
                    // pass there would certify a text the predicate never judged.
                    // A shard whose strict check refused for a sorry has its verdict; a
                    // certifying audit could not change the answer, so it takes the diagnostic
                    // audit alone too (`shard_audit_certifies`).
                    let audit_mode = if shard_audit_certifies(strict, certifiable, strict_on_cone) {
                        crate::zygote::AuditSorryMode::CertifyThenDiagnose
                    } else {
                        crate::zygote::AuditSorryMode::Diagnostic
                    };
                    let (out, audit_rep) = crate::zygote::run_audited_lean_shard_with_sorry_report(
                        store,
                        Path::new(&lean_bin),
                        &env_vars,
                        Some(canon_dir),
                        &shard_src_owned,
                        &single_set,
                        &expected_pair,
                        &file_lean_args,
                        Some(crate::zygote::remaining_timeout_ms(None, modulo_clock)),
                        audit_mode,
                    )?;
                    if !out.status.success() {
                        let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
                        let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
                        let combined_err = format!("{}\n{}", stdout, stderr);
                        let m_diags = extract_mismatch_diagnostics(&combined_err);
                        let m_suffix = format_mismatch_diagnostics_summary(&m_diags);
                        let h_suffix = maybe_append_hotspot_diagnostics_for_source(
                            store,
                            toolchain,
                            &local_lean_path,
                            &env_vars,
                            Path::new(&lean_bin),
                            &shard_src_owned,
                            Some(&orig_display),
                            &file_lean_args,
                            &combined_err,
                        );
                        anyhow::bail!(
                            "Check failed for `{}` in {} (lines {}..={}):\n{}{}{}",
                            shard.decl_name(),
                            orig_display,
                            shard.start_line,
                            shard.end_line,
                            combined_err,
                            m_suffix,
                            h_suffix
                        );
                    }
                    // A certifying refusal beside the diagnostic pass (a failing diagnostic
                    // bailed above) is sorry in the closure, so the shard is not clean even
                    // when the diagnostic report names no sorry; so is a strict refusal for a
                    // sorry, which survives this modulo route's failed import
                    // (`shard_audit_class`).
                    let audit_class = shard_audit_class(
                        strict,
                        certifiable,
                        audit_rep.certification,
                        audit_rep.used_sorry || !audit_rep.sorry_decls.is_empty(),
                        audit_rep.certifies(),
                    );
                    if audit_class == ShardAuditClass::Policy {
                        // Verified with no sorry reported, outside the predicate: the
                        // diagnostic audit certifies nothing. Never stored, nothing to blame.
                        policy_verified += 1;
                    } else if audit_class == ShardAuditClass::Uncertified {
                        // Verified with no sorry, but no certifying verdict: never stored, and
                        // nothing to blame, so the uncertified class. A clean file's shard runs
                        // `CertifyThenDiagnose`, whose certifying outcome is `Certified`,
                        // `Refused` or `Unfinished` once the compile succeeded (a failed
                        // compile bailed above), and `audit_clean` excludes `Refused`; so only
                        // `Unfinished` gets here for it. A shard certifiable only on its cone
                        // ran the diagnostic audit alone, which reads `NotAttempted`.
                        match audit_rep.certification {
                            crate::zygote::AuditCertification::Unfinished => {}
                            crate::zygote::AuditCertification::NotAttempted if strict_on_cone => {}
                            other => debug_assert!(
                                false,
                                "a clean audit with no certifying verdict reads Unfinished, never {other:?}"
                            ),
                        }
                        uncertified_verified += 1;
                    } else if audit_class == ShardAuditClass::Clean {
                        clean_verified += 1;
                        if !degraded {
                            let shard_dur_ms = (shard_t0.elapsed().as_millis() as i64).max(1);
                            let receipt = make_attested_shard_receipt_bytes(
                                shard.decl_name(),
                                &shard.prefix_env_hash,
                                &shard.stmt_hash,
                                &shard.proof_hash,
                                now,
                                attested_kths.get(shard_key).map(String::as_str),
                            )?;
                            clean_batch_items.push((
                                shard_key.clone(),
                                shard.decl_name().to_string(),
                                receipt,
                                shard_dur_ms,
                            ));
                        }
                    } else {
                        policy_verified += 1;
                        file_used_sorry = true;
                        fold_shard_sorry_holders(
                            &mut file_sorry_decls,
                            shard.decl_name(),
                            true,
                            &strict_named,
                            audit_rep.sorry_decls,
                        );
                    }
                }
                // A follow-up's time (the modulo run after a strict run, and any audit after
                // it) is the shard's own; no later shard's first run pays for it.
                if shard_modulo_on_own_budget(strict) {
                    followup_spent += modulo_clock.elapsed();
                }
            }

            // Every miss above verified (a failure bails), in one of three classes: a clean
            // verify OWES its receipt; a verify that passed only modulo sorry, with no sorry
            // used, after a strict check that reached no verdict on the shard (it did not
            // finish, or its cone check refused) is not certified (never stored, nothing to
            // blame); and any other modulo-sorry
            // verify is never stored on any env (policy). The last two verify again on the
            // next run. A degrade blames only the clean class. The batch is empty under a
            // degrade by construction (the mints above never built one), so
            // `clean_shards_cached` says what was stored.
            debug_assert_eq!(
                clean_verified + uncertified_verified + policy_verified,
                uncached_shards.len(),
                "every miss is counted in exactly one class"
            );
            let left_unpublished = publish_sharded_clean_receipts(
                store,
                toolchain,
                &clean_batch_items,
                &attested_kths,
            )?;
            // The note reads `partial` for an uncertified verify, which a strict check that
            // fails the same way every time (an import it cannot load, or a cone that misses
            // a dependency) repeats on every run; one line names it, so the shortfall is not
            // silent.
            if uncertified_verified > 0 {
                eprintln!(
                    "[turbo-lean] warning: `{}` has {} shard(s) the strict check reached no verdict on (it crashed, timed out or failed its import, or the check of the shard's dependency cone refused); they verified only modulo sorry, are not stored, and verify again on the next run",
                    file.display(),
                    uncertified_verified
                );
            }
            file_sorry_decls.sort();
            file_sorry_decls.dedup();
            let dur_ms = t0.elapsed().as_millis() as i64;
            let status_str = if file_used_sorry {
                "verified_modulo_sorry"
            } else {
                "file_verified"
            };
            let mut out_json = serde_json::json!({
                "status": status_str,
                "allow_sorry": true,
                "used_sorry": file_used_sorry,
                "sorry_count": file_sorry_decls.len(),
                "sorry_decls": file_sorry_decls,
                "mode": "modulo_sorry_shards",
                "file": file.display().to_string(),
                "shard_hits": hits,
                "shard_misses": misses,
                "clean_shards_cached": clean_batch_items.len(),
                "uncertified_verified": uncertified_verified,
                "policy_verified": policy_verified,
                "lake_env_cache_hit": env_cache_hit,
                "interface_hash": split.interface_hash,
                "elapsed_ms": dur_ms
            });
            kernel_prov.insert_json_fields(&mut out_json);
            // The facts the mint gates read: each class's count, and the arm's one degrade
            // binding. A skipped clean verify reads skipped with the reason, an uncertified
            // verify reads `partial`, and a sorry verify reads (false, not_due). The publish
            // adds its own fact: a clean receipt the next run's lookup cannot serve turns
            // `stored` into `partial`.
            super::note_receipts_state(
                &mut out_json,
                sharded_receipts_outcome(
                    clean_verified,
                    uncertified_verified,
                    policy_verified,
                    degraded,
                    left_unpublished,
                ),
                super::split_degrade_reason(split),
                file,
            );
            // The word the human lines give the CLEAN verifies is the clean class's own
            // outcome (`sharded_clean_word`), read off the same facts as the note above: the
            // degrade binding and the publish's own. Both lines name the uncertified and
            // policy verifies beside them (`sharded_miss_words`), so their counts match
            // `shard_misses`.
            let persisted_word = sharded_clean_word(degraded || left_unpublished, clean_verified);
            crate::phase_timing::record_active_span_since("elaboration", elab_started);
            if emit_stdout {
                if json_output {
                    println!("{}", serde_json::to_string_pretty(&out_json)?);
                } else if file_used_sorry {
                    println!(
                        "[turbo-lean] VERIFIED MODULO SORRY {} ({} sorry decl(s): [{}], {} clean hits, {}, interface_hash={}.., {} ms)",
                        file.display(),
                        file_sorry_decls.len(),
                        file_sorry_decls.join(", "),
                        hits,
                        sharded_miss_words(
                            clean_verified,
                            uncertified_verified,
                            policy_verified,
                            persisted_word
                        ),
                        &split.interface_hash[..12],
                        dur_ms
                    );
                } else {
                    println!(
                        "[turbo-lean] VERIFIED {} ({} hits, {}, interface_hash={}.., {} ms)",
                        file.display(),
                        hits,
                        sharded_miss_words(
                            clean_verified,
                            uncertified_verified,
                            policy_verified,
                            persisted_word
                        ),
                        &split.interface_hash[..12],
                        dur_ms
                    );
                }
            }
            return Ok(out_json);
        }

        // Whole-file modulo-sorry path when the file is not eligible for per-theorem sharding:
        // never publish any shard or file receipt to `TheoremProofCAS`.
        let mut zygote_env = env_vars.clone();
        zygote_env
            .entry("TURBO_LEAN_CALLER_CWD".to_string())
            .or_insert_with(|| canon_dir.to_string_lossy().to_string());
        let can_audit_in_zygote = !src.contains("IO.Process.exit")
            && !src.lines().take(20).any(|l| {
                let t = l.split("--").next().unwrap_or(l).trim();
                t == "module" || t.starts_with("module ")
            });
        let mut whole_verified = false;
        let mut eval_stdout_text = String::new();
        let mut eval_messages: Vec<String> = Vec::new();
        if can_audit_in_zygote {
            let rep = crate::zygote::eval_with_zygote_pool_audit_all_modulo_sorry(
                store,
                toolchain,
                &local_lean_path,
                &zygote_env,
                Path::new(&lean_bin),
                src,
                Some(&canon_resolved_initial.to_string_lossy()),
                Some(crate::zygote::remaining_timeout_ms(None, *t0)),
                &file_lean_args,
                true,
            )?;
            if rep.import_ok && rep.ok && !rep.crashed && !rep.timed_out {
                crate::zygote::verify_attested_decl_types(&rep.decl_types, &original_types)?;
                whole_verified = true;
                eval_stdout_text = rep.stdout;
                eval_messages = rep.messages;
                file_used_sorry |= rep.used_sorry || !rep.sorry_decls.is_empty();
                for sd in rep.sorry_decls {
                    if !file_sorry_decls.contains(&sd) {
                        file_sorry_decls.push(sd);
                    }
                }
            } else if rep.crashed || rep.timed_out || rep.import_ok {
                let raw_err = rep
                    .errors
                    .join("\n")
                    .replace("<zygote-decl>", &orig_display)
                    .replace("<zygote-shard>", &orig_display);
                let m_diags = extract_mismatch_diagnostics(&raw_err);
                let m_suffix = format_mismatch_diagnostics_summary(&m_diags);
                let h_fmt = crate::zygote::format_hotspot_diagnostics(
                    &rep.timeout_hotspots,
                    &rep.simp_hotspots,
                );
                let h_suffix = if h_fmt.is_empty() {
                    String::new()
                } else {
                    format!("\n{h_fmt}")
                };
                anyhow::bail!(
                    "lean check failed for {orig_display}:\n{raw_err}{m_suffix}{h_suffix}"
                );
            }
        }
        if !whole_verified {
            let names: HashSet<String> = split.shards.iter().map(|s| s.rooted_name()).collect();
            let (out, audit_rep) = crate::zygote::run_audited_lean_shard_at_with_full_report(
                &store.root,
                &store.fast_staging_dir(),
                Path::new(&lean_bin),
                &env_vars,
                Some(canon_dir),
                Some(canon_resolved_initial),
                src,
                &names,
                false,
                crate::zygote::AuditSorryMode::Diagnostic,
                &original_types,
                &file_lean_args,
                Some(crate::zygote::remaining_timeout_ms(None, *t0)),
            )
            .with_context(|| format!("Check failed for {}", file.display()))?;
            if !out.status.success() {
                let stderr = String::from_utf8_lossy(&out.stderr);
                let stdout = String::from_utf8_lossy(&out.stdout);
                let combined_err = format!("{}\n{}", stdout, stderr);
                let h_suffix = maybe_append_hotspot_diagnostics_for_source(
                    store,
                    toolchain,
                    &local_lean_path,
                    &env_vars,
                    Path::new(&lean_bin),
                    src,
                    Some(&orig_display),
                    &file_lean_args,
                    &combined_err,
                );
                anyhow::bail!(
                    "Check failed for {}:\n{}{}",
                    file.display(),
                    combined_err,
                    h_suffix
                );
            }
            eval_stdout_text = String::from_utf8_lossy(&out.stdout).to_string();
            file_used_sorry |= audit_rep.used_sorry || !audit_rep.sorry_decls.is_empty();
            file_sorry_decls = audit_rep.sorry_decls;
        }
        file_sorry_decls.sort();
        file_sorry_decls.dedup();
        let dur_ms = t0.elapsed().as_millis() as i64;
        let status_str = if file_used_sorry {
            "verified_modulo_sorry"
        } else {
            "file_verified"
        };
        let mut out_json = serde_json::json!({
            "status": status_str,
            "allow_sorry": true,
            "used_sorry": file_used_sorry,
            "sorry_count": file_sorry_decls.len(),
            "sorry_decls": file_sorry_decls,
            "mode": "whole_file_modulo_sorry",
            "file": file.display().to_string(),
            "shard_hits": hits,
            "shard_misses": misses,
            "lake_env_cache_hit": env_cache_hit,
            "interface_hash": split.interface_hash,
            "stdout": eval_stdout_text,
            "messages": eval_messages,
            "elapsed_ms": dur_ms
        });
        report_target(&mut out_json, false);
        kernel_prov.insert_json_fields(&mut out_json);
        // This arm never publishes (see its head), so a run with misses verified
        // without storing on ANY env: the policy pairing, never a degrade's blame.
        super::note_receipts_outcome(
            &mut out_json,
            misses > 0,
            false,
            split.deps_degraded(),
            None,
            file,
        );
        crate::phase_timing::record_active_span_since("elaboration", elab_started);
        if emit_stdout {
            if json_output {
                println!("{}", serde_json::to_string_pretty(&out_json)?);
            } else if file_used_sorry {
                println!(
                    "[turbo-lean] VERIFIED MODULO SORRY {} ({} sorry decl(s): [{}], interface_hash={}.., {} ms)",
                    file.display(),
                    file_sorry_decls.len(),
                    file_sorry_decls.join(", "),
                    &split.interface_hash[..12],
                    dur_ms
                );
            } else {
                println!(
                    "[turbo-lean] VERIFIED {} (interface_hash={}.., {} ms)",
                    file.display(),
                    &split.interface_hash[..12],
                    dur_ms
                );
            }
        }
        return Ok(out_json);
    }

    if !hygiene_deferrable {
        if !crate::zygote::daemon_disabled() {
            if src.is_empty() {
                *src = fs::read_to_string(resolved_file).unwrap_or_default();
            }
            let (imports_csv, _) = crate::zygote::split_shard_for_zygote(src);
            if !imports_csv.is_empty() && imports_csv != "Init" && imports_csv != "__PRELUDE__" {
                let existing_daemon = crate::zygote::has_active_local_zygote_daemon(store);
                if !existing_daemon {
                    if let Ok((ev, _)) = resolve_lake_env(store, canon_dir) {
                        let lb = resolve_lean_bin(canon_dir)?;
                        let lp = resolve_remote_lean_path(canon_dir, Some(&ev));
                        let _ = crate::zygote::try_local_zygote_eval_with_args(
                            store,
                            &ev,
                            Path::new(&lb),
                            toolchain,
                            &lp,
                            &split.imports_header,
                            None,
                            30_000,
                            &file_lean_args,
                        );
                    }
                }
            }
        }
        anyhow::bail!(
            "Soundness hygiene violation in {}: {}",
            file.display(),
            if split.hygiene.disallowed_items().is_empty() {
                "file contains sorry/admit or forbidden axioms".to_string()
            } else {
                split.hygiene.disallowed_items().join(", ")
            }
        );
    }

    if hygiene_strictly_clean
        && misses == 0
        && !split.shards.is_empty()
        && (split.eligible_for_sharding || (split.has_ambiguous_scope && !split.hygiene.has_impure_metaprograms))
    {
        let elapsed_ms = t0.elapsed().as_millis();
        let mut out_json = serde_json::json!({
            "status": "all_shards_cached",
            "file": file.display().to_string(),
            "shard_hits": hits,
            "shard_misses": 0,
            "interface_hash": split.interface_hash,
            "elapsed_ms": elapsed_ms
        });
        report_target(&mut out_json, true);
        insert_allow_sorry_fields(&mut out_json, allow_sorry, false, &[]);
        kernel_prov.insert_json_fields(&mut out_json);
        // Every shard hit: nothing was owed the store.
        super::note_receipts_persisted(
            &mut out_json,
            true,
            super::ReceiptsPersistence::NotDue,
            None,
            file,
        );
        if emit_stdout {
            if json_output {
                println!("{}", serde_json::to_string_pretty(&out_json)?);
            } else {
                println!(
                    "[turbo-lean] ALL {} THEOREM SHARDS CACHED in {} ({} ms)",
                    hits,
                    file.display(),
                    elapsed_ms
                );
            }
        }
        return Ok(out_json);
    }

    let requested_jobs = default_parallel_jobs(jobs);

    // Marked keys never go on the wire. A degraded split's keys all carry the marker, and
    // the server's store refuses them as the local one does, so a remote verify could seed
    // no shared cache; the split takes the local arms instead, which verify fail-closed and
    // report the skip, and one stderr line names the decline when a remote is configured.
    // This is the binding every arm below reads (the remote gate, both local arms' publish
    // gates and their summaries); its drift belt runs once, per key, before the gate reads
    // the keys.
    let wire_degraded = super::split_keys_degraded(
        split.deps_degraded(),
        uncached_shards.iter().map(|(k, _)| k.as_str()),
    );
    let remote_shape =
        hygiene_strictly_clean && split.eligible_for_sharding && !uncached_shards.is_empty();
    // The shared entrance: a degrade declines, with its stderr line, and only then is a
    // request possible. (A kernel a remote verify cannot stand for was declined before this
    // arm ran, so `remote_http` is already `None` under one.)
    let remote_url = if remote_shape {
        super::remote_entrance(remote_http, wire_degraded)
            .announce(file, super::split_degrade_reason(split))
    } else {
        None
    };
    // The request's search path, from the one shared derivation. Its sentinel answer
    // (None) means no request is sent: the file verifies on the local arms below, and one
    // stderr line says the configured remote was skipped.
    let remote_lean = match remote_url {
        Some(_) => {
            let lean = super::remote_request_lean_path(store, canon_dir, db_warm_on_open)?;
            if lean.is_none() {
                super::note_remote_declined_for_search_path(file);
            }
            lean
        }
        _ => None,
    };
    if remote_shape && !wire_degraded {
        if let (Some(remote_url), Some((env_cache_hit, lean_path_str))) = (remote_url, remote_lean)
        {
            let elab_started = Instant::now();
            if src.is_empty() {
                *src = fs::read_to_string(resolved_file)
                    .with_context(|| format!("Failed to read {}", resolved_file.display()))?;
            }
            let effective_jobs = requested_jobs.min(uncached_shards.len());
            let uncached_names: HashSet<String> = uncached_shards
                .iter()
                .map(|(_, s)| s.rooted_name())
                .collect();
            // Each request item and the shard's own decl name, the name this file's lookup
            // passes, come out of one map, so the read-back below pairs them one to one.
            let (req_items, req_decls): (Vec<pack::CheckShardBatchItem>, Vec<&str>) =
                uncached_shards
                    .iter()
                    .map(|(k, s)| {
                        let item = pack::CheckShardBatchItem {
                            shard_key: k.clone(),
                            decl_name: s.rooted_name(),
                            prefix_env_hash: s.prefix_env_hash.clone(),
                            stmt_hash: s.stmt_hash.clone(),
                            proof_hash: s.proof_hash.clone(),
                            expected_kernel_type_hash: attested_kths.get(k).cloned(),
                        };
                        (item, s.decl_name())
                    })
                    .unzip();

            let mut remote_resp = if split.shards.len() <= 1 {
                None
            } else {
                resolve_replayed_prebuilt_module_import(store, canon_dir, canon_resolved_initial)
                    .and_then(|mod_imp| {
                        splitter::build_fast_olean_shard_source_with_split(
                            src,
                            split,
                            &mod_imp,
                            &uncached_names,
                        )
                    })
                    .and_then(|fast_src| {
                        pack::offload_check_shards_batch_http(
                            store,
                            remote_url,
                            &req_items,
                            &fast_src,
                            "trusted",
                            toolchain,
                            &lean_path_str,
                            &file_lean_args,
                        )
                        .ok()
                    })
                    .filter(|r| r.ok)
            };

            if remote_resp.is_none() {
                let coalesced_src = splitter::build_coalesced_shard_source(src, &uncached_names);
                let r = pack::offload_check_shards_batch_http(
                    store,
                    remote_url,
                    &req_items,
                    &coalesced_src,
                    "trusted",
                    toolchain,
                    &lean_path_str,
                    &file_lean_args,
                )?;
                if !r.ok {
                    anyhow::bail!(
                        "Remote batch shard check failed on {}: {}",
                        remote_url,
                        r.error.unwrap_or(r.stderr)
                    );
                }
                remote_resp = Some(r);
            }

            let resp = remote_resp.unwrap();
            let dur_ms = t0.elapsed().as_millis() as i64;
            let mut out_json = serde_json::json!({
                "status": "file_verified",
                "mode": "remote_coalesced_shards",
                "remote_url": remote_url,
                "remote_cache_hits": resp.cache_hits,
                "remote_verified": resp.verified_count,
                "server_elapsed_ms": resp.elapsed_ms,
                "file": file.display().to_string(),
                "shard_hits": hits,
                "shard_misses": misses,
                "parallel_jobs": effective_jobs,
                "lake_env_cache_hit": env_cache_hit,
                "interface_hash": split.interface_hash,
                "elapsed_ms": dur_ms
            });
            kernel_prov.insert_json_fields(&mut out_json);
            // The receipts this arm mints land in BOTH stores: the remote's cache serves
            // its re-checks, and the offload helper publishes LOCAL
            // `client-attested-v1:<shard_key>` rows through the gated batch entrance (the
            // attested key concatenates the shard key, so a marker rides into it), but only
            // for items the reply attested. So the stored half reads BACK whether this
            // file's own lookup would serve each item (its attested-receipt test on each
            // shard's `decl_name()`, and the attested form only where the lookup reads it:
            // strictly clean, no `--allow-sorry`), and a failed read reports the receipts
            // as not persisted rather than failing a verified file; the degrade half reads
            // the wire keys, which the entrance above keeps unmarked.
            // `req_items` and `req_decls` are the two halves of one unzip, so this pairs
            // every item with its own shard's name and drops none.
            let lookups: Vec<(&pack::CheckShardBatchItem, &str)> =
                req_items.iter().zip(req_decls.iter().copied()).collect();
            let unstored = super::items_lookup_would_not_serve(
                store,
                &lookups,
                hygiene_strictly_clean && !allow_sorry,
                file,
            );
            let persisted =
                super::note_wire_receipts_persisted(&mut out_json, &req_items, unstored, file);
            crate::phase_timing::record_active_span_since("elaboration", elab_started);
            if emit_stdout {
                if json_output {
                    println!("{}", serde_json::to_string_pretty(&out_json)?);
                } else {
                    println!(
                        "[turbo-lean] VERIFIED {} via remote_coalesced_shards on {} ({} local hits, {} remote hits, {} remote verified{}, {} ms)",
                        file.display(),
                        remote_url,
                        hits,
                        resp.cache_hits,
                        resp.verified_count,
                        if persisted { "" } else { ", receipts NOT persisted" },
                        dur_ms
                    );
                }
            }
            return Ok(out_json);
        }
    }

    let t0 = &prewarm_local_check_zygote(store, canon_dir, toolchain, t0)?;
    let elab_started = Instant::now();
    let use_parallel_shards =
        hygiene_strictly_clean && split.eligible_for_sharding && !uncached_shards.is_empty();

    let proj_build_verified = split.hygiene.is_clean_for_certification()
        && cached_file_blake3
            .map(|h| is_file_hash_verified_in_lake_build(canon_dir, canon_resolved_initial, h))
            .unwrap_or_else(|| {
                if src.is_empty() {
                    *src = fs::read_to_string(resolved_file).unwrap_or_default();
                }
                is_file_verified_in_lake_build(canon_dir, canon_resolved_initial, src)
            });
    let prebuilt_batch_mod =
        resolve_replayed_prebuilt_module_import(store, canon_dir, canon_resolved_initial);
    let fast_verified_batch =
        use_parallel_shards && proj_build_verified && prebuilt_batch_mod.is_some();

    // The two arms below resolve from DISK alone (no env at all for the fast batch; a
    // disk-walked remote path for the daemon arm), so they report `lake_env_cache_hit`
    // false whatever the store's warm flag says (`remote_lean_path_from_store`).
    let (env_vars, env_cache_hit, lean_bin, local_lean_path) = if fast_verified_batch {
        (
            HashMap::new(),
            false,
            resolve_lean_bin(canon_dir)?,
            String::new(),
        )
    } else {
        let fast_lib_lean = canon_dir.join(".lake/build/lib/lean");
        let has_pkg_lib_dir = canon_dir.join(".lake/packages").is_dir();
        let has_local_daemon = crate::zygote::has_active_local_zygote_daemon(store);
        if !has_pkg_lib_dir && fast_lib_lean.exists() && has_local_daemon {
            let lp = resolve_remote_lean_path(canon_dir, None);
            let mut fast_ev = HashMap::new();
            fast_ev.insert("LEAN_PATH".to_string(), lp.clone());
            (fast_ev, false, resolve_lean_bin(canon_dir)?, lp)
        } else {
            let (ev, ech) = resolve_lake_env(store, canon_dir)?;
            let lb = resolve_lean_bin(canon_dir)?;
            let lp = if fast_lib_lean.exists() || has_pkg_lib_dir {
                resolve_remote_lean_path(canon_dir, None)
            } else {
                resolve_remote_lean_path(canon_dir, Some(&ev))
            };
            (ev, ech, lb, lp)
        }
    };

    if use_parallel_shards {
        // This arm's ONE degrade binding, read by both publish gates and the summary: the
        // entrance's fail-closed binding over these same keys.
        let degraded = wire_degraded;
        let effective_jobs = requested_jobs.min(uncached_shards.len());
        let uncached_names: HashSet<String> = uncached_shards
            .iter()
            .map(|(_, s)| s.rooted_name())
            .collect();
        let batch_t0 = Instant::now();

        let expected_batch_types: Vec<(String, String)> = uncached_shards
            .iter()
            .filter_map(|(k, s)| {
                attested_kths
                    .get(k)
                    .map(|kth| (s.decl_name().to_string(), kth.clone()))
            })
            .collect();
        let mut batch_succeeded = if fast_verified_batch {
            if let (Some(ref mod_imp), Ok(cfg)) = (
                &prebuilt_batch_mod,
                crate::module_builder::resolve_project_config(canon_dir),
            ) {
                let lp = resolve_remote_lean_path(canon_dir, None);
                crate::zygote::audit_compiled_shard_module_with_zygote(
                    store,
                    &cfg,
                    mod_imp,
                    &lp,
                    &[],
                    &[],
                    &uncached_names,
                    &expected_batch_types,
                    false,
                )
                .is_ok()
            } else {
                false
            }
        } else {
            false
        };
        if !batch_succeeded && src.is_empty() {
            *src = fs::read_to_string(resolved_file)
                .with_context(|| format!("Failed to read {}", resolved_file.display()))?;
        }
        let pruned_batch_src = (!batch_succeeded)
            .then(|| splitter::build_pruned_imports_shard_source(src, &uncached_names))
            .flatten();
        let fast_batch_src = (!batch_succeeded)
            .then(|| {
                prebuilt_batch_mod.as_ref().and_then(|mod_imp| {
                    if split.shards.len() > 1 {
                        splitter::build_fast_olean_shard_source_with_split(
                            src,
                            split,
                            mod_imp,
                            &uncached_names,
                        )
                    } else {
                        None
                    }
                })
            })
            .flatten();

        let make_batch_zreq = |cand_src: &str| pack::CheckShardHttpRequest {
            decl: "__coalesced_batch__".to_string(),
            shard_key: uncached_shards[0].0.clone(),
            shard_source: cand_src.to_string(),
            interface_hash: split.interface_hash.clone(),
            prefix_env_hash: String::new(),
            stmt_hash: String::new(),
            proof_hash: String::new(),
            toolchain: toolchain.to_string(),
            lean_path: local_lean_path.clone(),
            skip_cas_lock: true,
            allowed_axioms: Some(splitter::extra_allowed_axiom_patterns()),
            lean_args: file_lean_args.clone(),
            targets: uncached_names.iter().cloned().collect(),
            expected_kernel_type_hash: None,
        };

        for cand_src in [pruned_batch_src.as_deref(), fast_batch_src.as_deref()]
            .into_iter()
            .flatten()
        {
            if !batch_succeeded {
                if let Ok(Some(reply)) = pack::try_local_zygote_check_shard_detailed(
                    store,
                    &env_vars,
                    &make_batch_zreq(cand_src),
                ) {
                    if let Some(dt) = reply.get("decl_types").and_then(|v| v.as_object()) {
                        let pairs: std::collections::BTreeMap<String, String> = dt
                            .iter()
                            .filter_map(|(k, v)| Some((k.clone(), v.as_str()?.to_string())))
                            .collect();
                        if crate::zygote::verify_attested_decl_types(&pairs, &expected_batch_types)
                            .is_ok()
                        {
                            batch_succeeded = true;
                        }
                    }
                }
            }
        }

        let mut coalesced_zygote_err: Option<String> = None;
        if !batch_succeeded {
            let coalesced_src = splitter::build_coalesced_shard_source(src, &uncached_names);
            match pack::try_local_zygote_check_shard_detailed(
                store,
                &env_vars,
                &make_batch_zreq(&coalesced_src),
            ) {
                Ok(Some(reply)) => {
                    let pairs: std::collections::BTreeMap<String, String> = reply
                        .get("decl_types")
                        .and_then(|v| v.as_object())
                        .map(|dt| {
                            dt.iter()
                                .filter_map(|(k, v)| Some((k.clone(), v.as_str()?.to_string())))
                                .collect()
                        })
                        .unwrap_or_default();
                    crate::zygote::verify_attested_decl_types(&pairs, &expected_batch_types)?;
                    batch_succeeded = true;
                }
                Ok(None) => {
                    let batch_out = crate::zygote::run_audited_lean_shard_with_types(
                        store,
                        Path::new(&lean_bin),
                        &env_vars,
                        Some(canon_dir),
                        &coalesced_src,
                        &uncached_names,
                        &expected_batch_types,
                        &file_lean_args,
                        Some(crate::zygote::remaining_timeout_ms(None, *t0)),
                    )
                    .context("Failed to execute `lean` on coalesced shard batch")?;
                    if batch_out.status.success() {
                        batch_succeeded = true;
                    }
                }
                Err(e) => {
                    coalesced_zygote_err = Some(e.to_string());
                }
            }
        }

        if !batch_succeeded {
            if let Some(daemon_err) = coalesced_zygote_err {
                let orig_display = file.display().to_string();
                let raw_err = daemon_err
                    .replace("<zygote-decl>", &orig_display)
                    .replace("<zygote-shard>", &orig_display);
                let m_diags = extract_mismatch_diagnostics(&raw_err);
                let m_suffix = format_mismatch_diagnostics_summary(&m_diags);
                let coalesced_src_for_diag =
                    splitter::build_coalesced_shard_source(src, &uncached_names);
                let h_suffix = maybe_append_hotspot_diagnostics_for_source(
                    store,
                    toolchain,
                    &local_lean_path,
                    &env_vars,
                    Path::new(&lean_bin),
                    &coalesced_src_for_diag,
                    Some(&orig_display),
                    &file_lean_args,
                    &raw_err,
                );
                if uncached_shards.len() == 1 {
                    let (_, shard) = uncached_shards[0];
                    anyhow::bail!(
                        "Check failed for `{}` in {} (lines {}..={}):\n{}{}{}",
                        shard.name,
                        orig_display,
                        shard.start_line,
                        shard.end_line,
                        raw_err,
                        m_suffix,
                        h_suffix
                    );
                }
                anyhow::bail!(
                    "Check failed for {}:\n{}{}{}",
                    orig_display,
                    raw_err,
                    m_suffix,
                    h_suffix
                );
            }
        }

        let (all_verified, verify_mode) = if batch_succeeded {
            let batch_dur_ms = batch_t0.elapsed().as_millis() as i64;
            let per_shard_ms = (batch_dur_ms / (uncached_shards.len() as i64).max(1)).max(1);
            let verified = uncached_shards
                .iter()
                .map(|(k, s)| (k.clone(), *s, per_shard_ms))
                .collect::<Vec<_>>();
            (verified, "coalesced_shards")
        } else {
            let local_zygote_url = pack::ensure_local_zygote_daemon(store, &env_vars);
            let store_root = store.root.as_path();
            let effective_jobs = if local_zygote_url.is_some() {
                effective_jobs.min(1)
            } else {
                effective_jobs
            };
            let next_idx = std::sync::atomic::AtomicUsize::new(0);
            let abort_flag = std::sync::atomic::AtomicBool::new(false);
            let src_ref: &str = src.as_str();
            #[allow(clippy::type_complexity)]
            let worker_results: Vec<
                Result<Vec<(String, &splitter::TheoremShard, i64)>>,
            > = std::thread::scope(|s| {
                let mut handles = Vec::with_capacity(effective_jobs);
                for _worker_id in 0..effective_jobs {
                    let next_idx_ref = &next_idx;
                    let abort_ref = &abort_flag;
                    let uncached_ref = &uncached_shards;
                    let canon_ref = canon_dir;
                    let env_ref = &env_vars;
                    let lean_bin_ref = &lean_bin;
                    let file_display = file.display().to_string();
                    let z_url_ref = local_zygote_url.as_deref();
                    let tc_ref = toolchain;
                    let lp_ref = &local_lean_path;
                    let iface_ref = &split.interface_hash;
                    let args_ref = &file_lean_args;
                    let kth_ref = &attested_kths;
                    let lean_phase = crate::zygote::lean_phase_mark();

                    handles.push(s.spawn(move || -> Result<Vec<(String, &splitter::TheoremShard, i64)>> {
                            let _lean_phase = crate::zygote::LeanPhaseGuard::resume(lean_phase);
                            let worker_store = TurboStore::open(Some(store_root))?;
                            let mut verified = Vec::new();
                            loop {
                                if abort_ref.load(std::sync::atomic::Ordering::Relaxed) {
                                    break;
                                }
                                let idx = next_idx_ref.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                                if idx >= uncached_ref.len() {
                                    break;
                                }
                                let (ref shard_key, shard) = uncached_ref[idx];
                                let rooted_target = shard.rooted_name();
                                let expected_kth = kth_ref.get(shard_key).cloned();
                                let expected_pair: Vec<(String, String)> = expected_kth
                                    .as_ref()
                                    .map(|k| vec![(shard.decl_name().to_string(), k.clone())])
                                    .unwrap_or_default();
                                let shard_t0 = Instant::now();
                                let shard_src_owned = if shard.shard_source.is_empty() {
                                    let single_set = HashSet::from([rooted_target.clone()]);
                                    splitter::build_coalesced_shard_source(src_ref, &single_set)
                                } else {
                                    shard.shard_source.clone()
                                };

                                if let Some(z_url) = z_url_ref {
                                    let zreq = pack::CheckShardHttpRequest {
                                        decl: shard.decl_name().to_string(),
                                        shard_key: shard_key.clone(),
                                        shard_source: shard_src_owned.clone(),
                                        interface_hash: iface_ref.clone(),
                                        prefix_env_hash: shard.prefix_env_hash.clone(),
                                        stmt_hash: shard.stmt_hash.clone(),
                                        proof_hash: shard.proof_hash.clone(),
                                        toolchain: tc_ref.to_string(),
                                        lean_path: lp_ref.clone(),
                                        skip_cas_lock: true,
                                        allowed_axioms: Some(
                                            splitter::extra_allowed_axiom_patterns(),
                                        ),
                                        lean_args: args_ref.clone(),
                                        targets: vec![rooted_target.clone()],
                                        expected_kernel_type_hash: expected_kth.clone(),
                                    };
                                    match pack::try_zygote_url_check_shard_inner_with_inflight_detailed(
                                        z_url,
                                        &zreq,
                                        || {},
                                    ) {
                                        Ok(Some(r)) => {
                                            if !expected_pair.is_empty() {
                                                let pairs: std::collections::BTreeMap<String, String> = r
                                                    .get("decl_types")
                                                    .and_then(|v| v.as_object())
                                                    .map(|dt| {
                                                        dt.iter()
                                                            .filter_map(|(k, v)| Some((k.clone(), v.as_str()?.to_string())))
                                                            .collect()
                                                    })
                                                    .unwrap_or_default();
                                                if let Err(e) = crate::zygote::verify_attested_decl_types(&pairs, &expected_pair) {
                                                    abort_ref.store(true, std::sync::atomic::Ordering::Relaxed);
                                                    anyhow::bail!(
                                                        "Parallel shard check failed for `{}` in {} (lines {}..={}):\n{}",
                                                        shard.decl_name(),
                                                        file_display,
                                                        shard.start_line,
                                                        shard.end_line,
                                                        e
                                                    );
                                                }
                                            }
                                            let shard_dur_ms = shard_t0.elapsed().as_millis() as i64;
                                            verified.push((shard_key.clone(), shard, shard_dur_ms));
                                            continue;
                                        }
                                        Ok(None) => {}
                                        Err(e) => {
                                            abort_ref.store(true, std::sync::atomic::Ordering::Relaxed);
                                            let raw_err = e
                                                .to_string()
                                                .replace("<zygote-decl>", &file_display)
                                                .replace("<zygote-shard>", &file_display);
                                            let m_diags = extract_mismatch_diagnostics(&raw_err);
                                            let m_suffix = format_mismatch_diagnostics_summary(&m_diags);
                                            let h_suffix = maybe_append_hotspot_diagnostics_for_source(
                                                &worker_store,
                                                tc_ref,
                                                lp_ref,
                                                env_ref,
                                                Path::new(lean_bin_ref),
                                                &shard_src_owned,
                                                Some(&file_display),
                                                args_ref,
                                                &raw_err,
                                            );
                                            anyhow::bail!(
                                                "Parallel shard check failed for `{}` in {} (lines {}..={}):\n{}{}{}",
                                                shard.decl_name(),
                                                file_display,
                                                shard.start_line,
                                                shard.end_line,
                                                raw_err,
                                                m_suffix,
                                                h_suffix
                                            );
                                        }
                                    }
                                }

                                let audit_one = HashSet::from([rooted_target]);
                                let out = match crate::zygote::run_audited_lean_shard_with_types(
                                    &worker_store,
                                    Path::new(lean_bin_ref),
                                    env_ref,
                                    Some(canon_ref),
                                    &shard_src_owned,
                                    &audit_one,
                                    &expected_pair,
                                    args_ref,
                                    Some(crate::zygote::remaining_timeout_ms(None, *t0)),
                                ) {
                                    Ok(o) => o,
                                    Err(e) => {
                                        abort_ref.store(true, std::sync::atomic::Ordering::Relaxed);
                                        anyhow::bail!(
                                            "Parallel shard check failed for `{}` in {} (lines {}..={}):\n{}",
                                            shard.name,
                                            file_display,
                                            shard.start_line,
                                            shard.end_line,
                                            e
                                        );
                                    }
                                };

                                if !out.status.success() {
                                    abort_ref.store(true, std::sync::atomic::Ordering::Relaxed);
                                    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
                                    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
                                    let combined_err = format!("{}\n{}", stdout, stderr);
                                    let m_diags = extract_mismatch_diagnostics(&combined_err);
                                    let m_suffix = format_mismatch_diagnostics_summary(&m_diags);
                                    let h_suffix = maybe_append_hotspot_diagnostics_for_source(
                                        &worker_store,
                                        tc_ref,
                                        lp_ref,
                                        env_ref,
                                        Path::new(lean_bin_ref),
                                        &shard_src_owned,
                                        Some(&file_display),
                                        args_ref,
                                        &combined_err,
                                    );
                                    anyhow::bail!(
                                        "Parallel shard check failed for `{}` in {} (lines {}..={}):\n{}{}{}",
                                        shard.name,
                                        file_display,
                                        shard.start_line,
                                        shard.end_line,
                                        combined_err,
                                        m_suffix,
                                        h_suffix
                                    );
                                }
                                let shard_dur_ms = shard_t0.elapsed().as_millis() as i64;
                                verified.push((shard_key.clone(), shard, shard_dur_ms));
                            }
                            Ok(verified)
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

            let mut verified = Vec::with_capacity(uncached_shards.len());
            let mut first_err: Option<anyhow::Error> = None;
            for wr in worker_results {
                match wr {
                    Ok(v) => verified.extend(v),
                    Err(e) => {
                        if first_err.is_none() {
                            first_err = Some(e);
                        }
                    }
                }
            }
            // Partial progress persists ONLY on the error path: a clean run reaches the
            // one gated publish below, so the degrade gate lives in one place per path.
            if first_err.is_some()
                && !verified.is_empty()
                && defer_shard_publish.is_none()
                && !degraded
            {
                let now = db::now_unix();
                let mut partial_items = Vec::with_capacity(verified.len());
                for (shard_key, shard, shard_dur_ms) in &verified {
                    if let Ok(receipt) = make_attested_shard_receipt_bytes(
                        shard.decl_name(),
                        &shard.prefix_env_hash,
                        &shard.stmt_hash,
                        &shard.proof_hash,
                        now,
                        attested_kths.get(shard_key).map(String::as_str),
                    ) {
                        partial_items.push((
                            shard_key.clone(),
                            shard.decl_name().to_string(),
                            receipt,
                            *shard_dur_ms,
                        ));
                    }
                }
                let _ = store.batch_publish_theorem_shards(toolchain, "trusted", &partial_items);
            }
            if let Some(e) = first_err {
                return Err(e);
            }
            (verified, "parallel_shards")
        };

        // A degraded dep list poisons every shard key this split produced (its belt entry
        // is unique to this one call), so the verify above stands but nothing persists or
        // defers: a receipt under such a key can never be read back by any later run.
        let publishable = if degraded { Vec::new() } else { all_verified };
        let receipts = publish_parallel_verified(
            store,
            toolchain,
            &file_lean_args,
            &attested_kths,
            publishable,
            defer_shard_publish.as_deref_mut(),
            degraded,
        )?;
        let dur_ms = t0.elapsed().as_millis() as i64;
        let mut out_json = serde_json::json!({
            "status": "file_verified",
            "mode": verify_mode,
            "file": file.display().to_string(),
            "shard_hits": hits,
            "shard_misses": misses,
            "parallel_jobs": effective_jobs,
            "lake_env_cache_hit": env_cache_hit,
            "interface_hash": split.interface_hash,
            "elapsed_ms": dur_ms
        });
        insert_allow_sorry_fields(&mut out_json, allow_sorry, false, &[]);
        kernel_prov.insert_json_fields(&mut out_json);
        // This arm publishes (or hands the caller's deferral vec) everything it
        // verified, so a degraded split withholds the store, and a receipt the next run's
        // lookup cannot serve reads `partial` (`publish_parallel_verified`).
        let persisted = super::note_receipts_state(
            &mut out_json,
            receipts,
            super::split_degrade_reason(split),
            file,
        );
        if emit_stdout {
            if json_output {
                println!("{}", serde_json::to_string_pretty(&out_json)?);
            } else {
                println!(
                    "[turbo-lean] VERIFIED {} via {} ({} hits, {} misses {}, interface_hash={}.., {} ms)",
                    file.display(),
                    verify_mode,
                    hits,
                    misses,
                    if persisted { "cached" } else { "NOT persisted" },
                    &split.interface_hash[..12],
                    dur_ms
                );
            }
        }
        // This arm verified locally: a run that sent its request returned from the remote
        // arm above, so none reaches here. A configured remote that was declined (a degrade
        // or an unresolved search path) or never applied is a local run, and the next run of
        // the same file declines the same way, so the local daemon is warmed for it. (One
        // declined for the kernel reaches this arm as no remote at all.)
        if !fast_verified_batch && !crate::zygote::daemon_disabled() {
            let ev = if env_vars.is_empty() {
                resolve_lake_env(store, canon_dir)
                    .map(|(m, _)| m)
                    .unwrap_or_default()
            } else {
                env_vars
            };
            pack::warm_local_zygote_daemon_nonblocking(store, &ev);
        }
        crate::phase_timing::record_active_span_since("elaboration", elab_started);
        Ok(out_json)
    } else {
        let needs_fresh_read = match cached_file_blake3 {
            None => true,
            Some(expected_hex) => {
                src.is_empty() || blake3::hash(src.as_bytes()).to_hex().as_str() != expected_hex
            }
        };
        let mut actual_hygiene_strictly_clean = hygiene_strictly_clean;
        if needs_fresh_read {
            *src = fs::read_to_string(resolved_file)
                .with_context(|| format!("Failed to read {}", resolved_file.display()))?;
            let actual_deps = compute_imported_olean_interface_hashes(src, canon_dir, None);
            // A degraded hash computation (no usable search dirs) carries a per-call belt
            // entry that makes every recomputation's DEP-FOLDED fields differ ON PURPOSE,
            // so the full divergence compare below would blame the SOURCE for what is
            // really the degrade. Under a degraded recomputation, compare only the
            // dep-independent fields instead of bailing outright: a large file whose
            // source did not change must still verify under a degraded env, exactly
            // like a small one whose cached hash matched.
            // ONE predicate on BOTH sides, by construction: the cached side's
            // `split.deps_degraded()` derives from the reason the splitter recorded through
            // `list_degrade_reason` over its dep list, so the fresh side calls the SAME
            // fold over its own: two separately spelled readers here could diverge and
            // bail on a clean, unchanged file. The reason rides along for the error text.
            let degraded_reason = crate::lake_build::list_degrade_reason(&actual_deps);
            // The agreement gate runs as soon as both degrade states are known: on a
            // mismatch nothing after it is usable, so the split, the hygiene scan and the
            // ambiguous-scope identity probe below would be wasted work.
            ensure_fresh_read_degrade_states_agree(file, split.deps_degraded(), degraded_reason)?;
            let mut actual_split = split_lean_source(src, &actual_deps);
            if split.has_ambiguous_scope {
                super::identity::resolve_scope_identities(
                    src, &mut actual_split.shards, canon_dir, resolved_file, false, allow_sorry, &[], Some(*t0),
                )?;
            }
            if !actual_split.hygiene.is_clean_or_deferred_to_kernel_gate() {
                anyhow::bail!(
                    "Soundness hygiene violation in {}: {}",
                    file.display(),
                    if actual_split.hygiene.disallowed_items().is_empty() {
                        "file contains sorry/admit or forbidden axioms".to_string()
                    } else {
                        actual_split.hygiene.disallowed_items().join(", ")
                    }
                );
            }
            actual_hygiene_strictly_clean &= actual_split.hygiene.is_clean_for_certification();
            // `interface_hash` is DEP-INDEPENDENT (its hasher starts unseeded and is fed
            // only source-skeleton text), so it compares in every arm: a prefix edit —
            // a new `open`, a helper body, an import line — must bail under a degraded
            // env too, with the same theorem texts.
            let dep_independent_diverged = actual_split.shards.len() != split.shards.len()
                || actual_split.interface_hash != split.interface_hash
                || actual_split
                    .shards
                    .iter()
                    .zip(split.shards.iter())
                    .any(|(a, b)| {
                        a.rooted_name() != b.rooted_name()
                            || a.stmt_hash != b.stmt_hash
                            || a.proof_hash != b.proof_hash
                    });
            if let Some(reason) = degraded_reason {
                // Both sides degraded (the gate above): only the dep-independent fields
                // can be compared (the belt entry moves every dep-folded one); a REAL
                // mismatch still bails, with the degrade named so the source is not
                // blamed for the belt.
                if dep_independent_diverged {
                    anyhow::bail!(
                        "[TurboLean.KernelGate] source `{}` diverged from cached split before whole-file verification (and its olean search dirs did not resolve: {reason})",
                        file.display()
                    );
                }
            } else if dep_independent_diverged
                || actual_split
                    .shards
                    .iter()
                    .zip(split.shards.iter())
                    .any(|(a, b)| a.prefix_env_hash != b.prefix_env_hash)
            {
                anyhow::bail!(
                    "[TurboLean.KernelGate] source `{}` diverged from cached split before whole-file verification",
                    file.display()
                );
            }
        }
        let orig_display = file.display().to_string();
        let mut verified_via_zygote_eval = false;
        let mut eval_stdout_text = String::new();
        let mut eval_messages: Vec<String> = Vec::new();
        let mut zygote_env = env_vars.clone();
        zygote_env
            .entry("TURBO_LEAN_CALLER_CWD".to_string())
            .or_insert_with(|| canon_dir.to_string_lossy().to_string());
        let whole_expected_types: Vec<(String, String)> = if split.has_ambiguous_scope {
            original_types
        } else {
            uncached_shards
            .iter()
            .filter_map(|(k, sh)| {
                attested_kths
                    .get(k)
                    .map(|kth| (sh.decl_name().to_string(), kth.clone()))
            })
            .collect()
        };
        // The audit checks the reported decl types against `whole_expected_types` itself; the
        // publish below reads each receipt's hash from `attested_kths`, so only the stdout
        // comes back.
        let run_cli_audit =
            |label: &str| -> Result<String> {
                let names: HashSet<String> = split.shards.iter().map(|s| s.rooted_name()).collect();
                let (out, _cli_types) = crate::zygote::run_audited_lean_shard_at_with_types_report(
                    &store.root,
                    &store.fast_staging_dir(),
                    Path::new(&lean_bin),
                    &env_vars,
                    Some(canon_dir),
                    Some(canon_resolved_initial),
                    src,
                    &names,
                    false,
                    &whole_expected_types,
                    &file_lean_args,
                    Some(crate::zygote::remaining_timeout_ms(None, *t0)),
                )
                .with_context(|| format!("{label} failed for {}", file.display()))?;
                if !out.status.success() {
                    let stdout = String::from_utf8_lossy(&out.stdout);
                    let stderr = String::from_utf8_lossy(&out.stderr);
                    let combined_err = format!("{stdout}\n{stderr}");
                    let h_suffix = maybe_append_hotspot_diagnostics_for_source(
                        store,
                        toolchain,
                        &local_lean_path,
                        &env_vars,
                        Path::new(&lean_bin),
                        src,
                        Some(&orig_display),
                        &file_lean_args,
                        &combined_err,
                    );
                    anyhow::bail!(
                        "{label} failed for {}:\n{combined_err}{h_suffix}",
                        file.display()
                    );
                }
                Ok(String::from_utf8_lossy(&out.stdout).to_string())
            };
        // Always run whole-file verification under the zygote's `strict_all` kernel gate first
        // when strictly hygiene-clean (`evalMode = false` -> `processCommandsChecked` +
        // `auditNewKernelDecls`, never un-gated `evalMode = true`), falling back to an isolated
        // scratch `.olean` audit only when per-declaration runtime allowlists (`[unsafe]` /
        // `[csimp]` / `[implemented_by]`) require `run_cli_audit` or the file cannot run inside
        // the zygote (`module` header or `IO.Process.exit`).
        // A directive followed by an apparent scope close can route a module
        // with no theorem shards here. Audit its compiled module directly:
        // the shard gate rejects even plain nested containers allowed in modules.
        let can_audit_in_zygote = actual_hygiene_strictly_clean
            && !(split.has_ambiguous_scope && split.shards.is_empty())
            && !src.contains("IO.Process.exit")
            && !src.lines().take(20).any(|l| {
                let t = l.split("--").next().unwrap_or(l).trim();
                t == "module" || t.starts_with("module ")
            });
        let mut kernel_audited = false;
        if can_audit_in_zygote {
            let rep = crate::zygote::eval_with_zygote_pool_audit_all(
                store,
                toolchain,
                &local_lean_path,
                &zygote_env,
                Path::new(&lean_bin),
                src,
                Some(&canon_resolved_initial.to_string_lossy()),
                Some(crate::zygote::remaining_timeout_ms(None, *t0)),
                &file_lean_args,
            )
            .with_context(|| format!("Check failed for {}", file.display()))?;
            if rep.import_ok && rep.ok && !rep.crashed && !rep.timed_out {
                if !whole_expected_types.is_empty() {
                    crate::zygote::verify_attested_decl_types(
                        &rep.decl_types,
                        &whole_expected_types,
                    )
                    .with_context(|| format!("Soundness audit failed for {}", file.display()))?;
                }
                if !crate::zygote::daemon_disabled() {
                    verified_via_zygote_eval = true;
                    eval_stdout_text = rep.stdout;
                    eval_messages = rep.messages;
                    kernel_audited = true;
                    if src.contains("#eval") {
                        match crate::zygote::try_local_zygote_eval_with_args(
                            store,
                            &zygote_env,
                            Path::new(&lean_bin),
                            toolchain,
                            &local_lean_path,
                            src,
                            Some(&canon_resolved_initial.to_string_lossy()),
                            0,
                            &file_lean_args,
                        )
                        .with_context(|| format!("Check failed for {}", orig_display))?
                        {
                            Some(eval_rep)
                                if eval_rep.import_ok
                                    && eval_rep.ok
                                    && !eval_rep.crashed
                                    && !eval_rep.timed_out =>
                            {
                                eval_stdout_text = eval_rep.stdout;
                                eval_messages = eval_rep.messages;
                            }
                            Some(eval_rep)
                                if eval_rep.crashed || eval_rep.timed_out || eval_rep.import_ok =>
                            {
                                let raw_err = eval_rep
                                    .errors
                                    .join("\n")
                                    .replace("<zygote-eval>", &orig_display)
                                    .replace("<zygote-decl>", &orig_display)
                                    .replace("<zygote-shard>", &orig_display);
                                anyhow::bail!("Check failed for {}:\n{}", orig_display, raw_err);
                            }
                            _ => {
                                // Daemon unavailable for `#eval` stream capture; run `run_cli_audit`
                                // so `#eval` stdout and `"mode": "whole_file"` are never silently dropped.
                                verified_via_zygote_eval = false;
                                kernel_audited = false;
                            }
                        }
                    }
                } else if !src.contains("#eval") {
                    eval_stdout_text = rep.stdout;
                    eval_messages = rep.messages;
                    kernel_audited = true;
                }
            } else if rep.crashed || rep.timed_out || rep.import_ok {
                let raw_err = rep
                    .errors
                    .join("\n")
                    .replace("<zygote-eval>", &orig_display)
                    .replace("<zygote-decl>", &orig_display)
                    .replace("<zygote-shard>", &orig_display);
                let m_diags = extract_mismatch_diagnostics(&raw_err);
                let m_suffix = format_mismatch_diagnostics_summary(&m_diags);
                let h_fmt = crate::zygote::format_hotspot_diagnostics(
                    &rep.timeout_hotspots,
                    &rep.simp_hotspots,
                );
                let h_suffix = if h_fmt.is_empty() {
                    maybe_append_hotspot_diagnostics_for_source(
                        store,
                        toolchain,
                        &local_lean_path,
                        &zygote_env,
                        Path::new(&lean_bin),
                        src,
                        Some(&orig_display),
                        &file_lean_args,
                        &raw_err,
                    )
                } else {
                    format!("\n{h_fmt}")
                };
                anyhow::bail!(
                    "Check failed for {}:\n{}{}{}",
                    orig_display,
                    raw_err,
                    m_suffix,
                    h_suffix
                );
            }
        }
        if !kernel_audited {
            eval_stdout_text = run_cli_audit("Check")?;
        }
        if emit_stdout && !json_output {
            if !eval_stdout_text.is_empty() {
                print!("{}", eval_stdout_text);
                if !eval_stdout_text.ends_with('\n') {
                    println!();
                }
            }
            for msg in &eval_messages {
                println!(
                    "{}",
                    msg.replace("<zygote-eval>", &orig_display)
                        .replace("<zygote-decl>", &orig_display)
                        .replace("<zygote-shard>", &orig_display)
                );
            }
        }
        let dur_ms = t0.elapsed().as_millis() as i64;
        // The summary reports THIS guard: with uncached shards in hand, only a strictly
        // clean hygiene verdict under a healthy env publishes them (a kernel-gate
        // deferral stores nothing, a degraded split's keys are refused), and the JSON
        // must not claim otherwise. No uncached shards = NOTHING OWED, whatever the
        // env: a degraded def-only file has no publish to skip, so it reads true —
        // `false` there would blame a store that was never due. A hygiene deferral
        // dominates a degrade: it reads the policy pairing (false, "not_due"), since the
        // arm would not have stored on a healthy env either. The two classes below are bound
        // here because the publish loop consumes `uncached_shards`. `degraded` is the
        // entrance's fail-closed binding over these same keys.
        //
        // The uncached shards fall into two classes. A KEYED shard is one the lookup above
        // has an expected kernel type hash for (`attested_kths`), so a receipt published for
        // it is served by this arm's next run. A HASHLESS one has none: a file that is
        // neither eligible for sharding nor in ambiguous scope (one with `#eval`, say)
        // leaves `attested_kths` empty, and that is a property of the source, so no run of
        // this arm can ever serve a row for it. It is verified and never published, a
        // policy class like a hygiene deferral, and the summary reads (false, not_due) for
        // it rather than `partial` on every warm run. (A `--decl` check of the same theorem
        // goes to the single-decl arm, which computes the decl's hash itself and stores its
        // own receipt; the lookup above leaves that row alone.)
        let keyed_owed = uncached_shards
            .iter()
            .any(|(k, _)| attested_kths.contains_key(k));
        let hashless_owed = uncached_shards
            .iter()
            .any(|(k, _)| !attested_kths.contains_key(k));
        let degraded = wire_degraded;
        // Set when a keyed shard the gate below publishes leaves no row the next run's
        // lookup serves: no lease for its key, a lease-backed write that wrote nothing, or a
        // row that fails the lookup's own test. The summary reads it, so it reports the
        // publishes that happened, not the ones the gate expected.
        let mut left_unpublished = false;
        // A degraded split pre-skips the shard publishes (economy): its marked keys
        // would be refused at the store's lease and batch gates anyway.
        if keyed_owed && actual_hygiene_strictly_clean && !degraded {
            let now = db::now_unix();
            let keyed_shards = uncached_shards
                .into_iter()
                .filter(|(k, _)| attested_kths.contains_key(k));
            if let Some(ref mut deferred) = defer_shard_publish {
                for (shard_key, shard) in keyed_shards {
                    // The caller publishes the deferral after its kernel verdict, so there is
                    // no row to read back yet.
                    let kth_opt = attested_kths.get(&shard_key).map(String::as_str);
                    let receipt = make_attested_shard_receipt_bytes(
                        shard.decl_name(),
                        &shard.prefix_env_hash,
                        &shard.stmt_hash,
                        &shard.proof_hash,
                        now,
                        kth_opt,
                    )?;
                    let standard_key =
                        compute_shard_key_with_args(toolchain, shard, &file_lean_args, None);
                    deferred.push(DeferredShardPublish {
                        engine_key: shard_key,
                        standard_key,
                        decl_name: shard.decl_name().to_string(),
                        receipt,
                        dur_ms,
                    });
                }
            } else {
                // The rows that landed, each with the hash the lookup expects for it, read
                // back after the loop by the lookup's own test.
                let mut landed: Vec<(String, &str, Option<&str>)> = Vec::new();
                for (shard_key, shard) in keyed_shards {
                    // Verification already ran above; this loop only builds and publishes
                    // receipts, so only a lease publishes one.
                    let lease =
                        match store.acquire_singleflight(&shard_key, toolchain, "theorem_shard", "trusted")? {
                            SingleflightOutcome::Leader(lease) => lease,
                            // A completed row already holds a receipt (a concurrent run's,
                            // or one a cold run's lookup never invalidated). This run's
                            // lookup did not serve it, so it is read back by the lookup's
                            // own test below, like a row this loop writes.
                            SingleflightOutcome::CacheHit { .. } => {
                                let lookup_kth = attested_kths.get(&shard_key).map(String::as_str);
                                landed.push((shard_key, shard.decl_name(), lookup_kth));
                                continue;
                            }
                            // Only a degrade-marked key answers `VerifyOnly`, and a degraded
                            // split never reaches this loop, so no shard here should; one
                            // that does persists nothing and the summary says so.
                            SingleflightOutcome::VerifyOnly => {
                                left_unpublished = true;
                                continue;
                            }
                        };
                    let kth_opt = attested_kths.get(&shard_key).map(String::as_str);
                    let receipt = make_attested_shard_receipt_bytes(
                        shard.decl_name(),
                        &shard.prefix_env_hash,
                        &shard.stmt_hash,
                        &shard.proof_hash,
                        now,
                        kth_opt,
                    )?;
                    let rel_path = format!("thm:{}", shard.decl_name());
                    let wrote = store
                        .publish_action_with_blob(
                            &lease,
                            &receipt,
                            "expr_shard",
                            &rel_path,
                            dur_ms,
                            "trusted",
                        )?
                        .is_some();
                    if wrote {
                        let lookup_kth = attested_kths.get(&shard_key).map(String::as_str);
                        landed.push((shard_key, shard.decl_name(), lookup_kth));
                    } else {
                        left_unpublished = true;
                    }
                }
                let rows: Vec<(&str, &str, Option<&str>)> = landed
                    .iter()
                    .map(|(key, decl, kth)| (key.as_str(), *decl, *kth))
                    .collect();
                // The plain key only: this arm writes no client-attested row.
                left_unpublished |= super::rows_lookup_would_not_serve(store, &rows, false, file) > 0;
            }
        }
        let mut out_json = serde_json::json!({
            "status": "file_verified",
            "mode": if verified_via_zygote_eval { "zygote_whole_file" } else { "whole_file" },
            "file": file.display().to_string(),
            "shard_hits": hits,
            "shard_misses": misses,
            "lake_env_cache_hit": env_cache_hit,
            "interface_hash": split.interface_hash,
            "stdout": eval_stdout_text,
            "messages": eval_messages,
            "elapsed_ms": dur_ms
        });
        report_target(&mut out_json, false);
        insert_allow_sorry_fields(&mut out_json, allow_sorry, false, &[]);
        kernel_prov.insert_json_fields(&mut out_json);
        let persisted = super::note_receipts_state(
            &mut out_json,
            whole_file_receipts_outcome(
                keyed_owed,
                hashless_owed,
                actual_hygiene_strictly_clean,
                degraded,
                left_unpublished,
            ),
            super::split_degrade_reason(split),
            file,
        );
        if emit_stdout {
            if json_output {
                println!("{}", serde_json::to_string_pretty(&out_json)?);
            } else {
                println!(
                    "[turbo-lean] VERIFIED {} ({} hits, {} misses {}, interface_hash={}.., {} ms)",
                    file.display(),
                    hits,
                    misses,
                    if persisted { "cached" } else { "NOT persisted" },
                    &split.interface_hash[..12],
                    dur_ms
                );
            }
        }
        // A local run, as in the arm above: a run that went remote returned before here.
        if !verified_via_zygote_eval && !crate::zygote::daemon_disabled() {
            pack::warm_local_zygote_daemon_nonblocking(store, &env_vars);
        }
        crate::phase_timing::record_active_span_since("elaboration", elab_started);
        Ok(out_json)
    }
}
