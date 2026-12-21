use super::*;
use crate::check::identity::{
    confirm_decl_identity_with_extra_dirs, match_expected_decl_identity, OleanDeclEntry,
};
use crate::check::single_decl::extract_decl_source_from_file;
use crate::lake_build::{
    compact_split_for_shm_cache, compute_shard_key, compute_shard_key_with_args, resolve_lean_bin,
    resolve_remote_lean_path,
};
use crate::pack;
use crate::pack::tests::session_fixture_root;
use std::collections::HashSet;

/// The whole-file fresh read's degrade gate, all four cells: the agreeing cells proceed,
/// and each MISMATCH cell bails NAMING both sides (`ensure_fresh_read_degrade_states_agree`).
#[test]
fn whole_file_fresh_read_degrade_mismatch_bails() {
    let f = Path::new("/p/File.lean");
    // Agreeing cells pass through: both healthy (the full compare runs after), both
    // degraded (the relaxed compare runs after).
    crate::check::single_file::ensure_fresh_read_degrade_states_agree(f, false, None)
        .expect("both healthy must proceed to the full compare");
    crate::check::single_file::ensure_fresh_read_degrade_states_agree(f, true, Some("r"))
        .expect("both degraded must proceed to the relaxed compare");
    // Mismatch cells bail, each naming the cached side and the fresh side.
    let fresh_degraded =
        crate::check::single_file::ensure_fresh_read_degrade_states_agree(f, false, Some("no-dirs"))
            .expect_err("fresh-degraded over a healthy cached split must bail");
    let msg = format!("{fresh_degraded:#}");
    assert!(
        msg.contains("cannot be re-verified against its cached split")
            && msg.contains("resolved when the split was cached")
            && msg.contains("do not resolve now (no-dirs)"),
        "the bail names both sides and the fresh reason: {msg}"
    );
    let cached_degraded =
        crate::check::single_file::ensure_fresh_read_degrade_states_agree(f, true, None)
            .expect_err("a healthy fresh read over a degraded cached split must bail");
    let msg = format!("{cached_degraded:#}");
    // "but resolve now on this read" pins the healthy-fresh WORDING: a bare "resolve now"
    // is also a substring of the other side's "do not resolve now (…)", so it would pass
    // whichever side the message named.
    assert!(
        msg.contains("did not resolve when the split was cached")
            && msg.contains("but resolve now on this read"),
        "the reverse mismatch names the degrade, never the source: {msg}"
    );
}

/// The persistence fields every summary carries, and the pairing the helper allows.
fn assert_receipts_fields(out: &serde_json::Value, want_persisted: bool, want_state: &str) {
    assert_eq!(
        out["receipts_persisted"], want_persisted,
        "receipts_persisted of {out}"
    );
    assert_eq!(
        out["receipts_persistence"], want_state,
        "receipts_persistence of {out}"
    );
    assert_eq!(
        out.get("degrade_reason").is_some(),
        want_state == "skipped_degraded",
        "the degrade reason rides exactly the skipped state: {out}"
    );
}

fn marked_test_key(reason: &str) -> String {
    format!(
        "{}:{reason}:fixture-hex",
        crate::lake_build::INVALID_SEARCH_DIRS_PREFIX
    )
}

/// Each legal (persisted, state) pairing sets both fields, and only the skipped state
/// carries the reason into the JSON.
#[test]
fn note_receipts_persisted_sets_both_fields_for_every_legal_pairing() {
    let subject = Path::new("Pairing.lean");
    let reason = crate::lake_build::DegradeReason::InvalidProjectLibDirs.as_str();
    for (persisted, state, degrade_reason, want) in [
        (true, ReceiptsPersistence::Stored, None, "stored"),
        (true, ReceiptsPersistence::NotDue, None, "not_due"),
        (false, ReceiptsPersistence::NotDue, None, "not_due"),
        (false, ReceiptsPersistence::SkippedDegraded, Some(reason), "skipped_degraded"),
        (false, ReceiptsPersistence::Partial, None, "partial"),
    ] {
        let mut out = serde_json::json!({});
        assert_eq!(
            note_receipts_persisted(&mut out, persisted, state, degrade_reason, subject),
            persisted
        );
        assert_receipts_fields(&out, persisted, want);
        assert_eq!(out.get("degrade_reason").and_then(|v| v.as_str()), degrade_reason);
    }
}

#[cfg(debug_assertions)]
#[test]
#[should_panic(expected = "illegal receipts pairing")]
fn note_receipts_persisted_refuses_a_false_stored_claim() {
    let mut out = serde_json::json!({});
    note_receipts_persisted(
        &mut out,
        false,
        ReceiptsPersistence::Stored,
        None,
        Path::new("Illegal.lean"),
    );
}

#[cfg(debug_assertions)]
#[test]
#[should_panic(expected = "illegal receipts pairing")]
fn note_receipts_persisted_refuses_a_true_skipped_claim() {
    let mut out = serde_json::json!({});
    note_receipts_persisted(
        &mut out,
        true,
        ReceiptsPersistence::SkippedDegraded,
        Some("r"),
        Path::new("Illegal.lean"),
    );
}

#[cfg(debug_assertions)]
#[test]
#[should_panic(expected = "illegal receipts pairing")]
fn note_receipts_persisted_refuses_a_true_partial_claim() {
    let mut out = serde_json::json!({});
    note_receipts_persisted(
        &mut out,
        true,
        ReceiptsPersistence::Partial,
        None,
        Path::new("Illegal.lean"),
    );
}

#[cfg(debug_assertions)]
#[test]
#[should_panic(expected = "the degrade reason rides exactly the skipped_degraded state")]
fn note_receipts_persisted_refuses_a_reason_without_the_skip() {
    let mut out = serde_json::json!({});
    note_receipts_persisted(
        &mut out,
        false,
        ReceiptsPersistence::NotDue,
        Some("r"),
        Path::new("Illegal.lean"),
    );
}

/// The remote-decl summary reports the outcome its caller computed, typed: a false that is
/// not a degrade keeps its own state and names no reason, the degraded skip names its
/// reason, and a stored publish reads stored.
#[test]
fn remote_decl_result_reports_the_typed_outcome() -> Result<()> {
    let prov = test_kernel_prov(crate::kernel::ResolvedKernelEngine::Standard, false);
    let reply = serde_json::json!({});
    let emit = |persistence, reason| {
        super::remote::emit_remote_decl_result(
            super::remote::RemoteDeclStdout {
                json_output: true,
                emit_stdout: false,
            },
            &prov,
            &reply,
            "remote_theorem_verified",
            "T.a",
            "key",
            "http://127.0.0.1:1",
            false,
            "ih",
            "peh",
            1,
            0,
            persistence,
            reason,
            Path::new("Remote.lean"),
        )
        .map(|(_, out)| out)
    };
    let partial = emit((false, ReceiptsPersistence::Partial), None)?;
    assert_eq!(partial["receipts_persistence"], "partial");
    assert_eq!(partial["receipts_persisted"], false);
    assert!(partial.get("degrade_reason").is_none(), "a non-degrade false names no reason");
    let skipped = emit((false, ReceiptsPersistence::SkippedDegraded), Some("invalid_project_lib_dirs"))?;
    assert_eq!(skipped["receipts_persistence"], "skipped_degraded");
    assert_eq!(skipped["degrade_reason"], "invalid_project_lib_dirs");
    let stored = emit((true, ReceiptsPersistence::Stored), None)?;
    assert_eq!(stored["receipts_persistence"], "stored");
    assert_eq!(stored["receipts_persisted"], true);
    Ok(())
}

/// A remote decl arm reports what its publish left in the store, read back, never the
/// gate's prediction: stored only when the plain key holds a row whose receipt names the
/// shard's `decl_name()` and the attested kernel type hash. A key with no row, a row that
/// records another type hash, a row only under the client-attested form (the arms write
/// the plain key alone) and a marked key the store refused all read partial, the last one
/// even when the caller's binding missed the marker. A degrade decides first, with a row
/// present. No toolchain is involved.
#[test]
fn remote_decl_read_back_reports_what_landed() -> Result<()> {
    use super::remote::remote_decl_receipts_outcome;
    use ReceiptsPersistence::{Partial, SkippedDegraded, Stored};
    // The session root binds before the env lock: its first use takes the lock.
    let fixture_root = session_fixture_root();
    let _guard = crate::pack::tests::env_test_lock()
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let dir = fixture_root.join(format!(
        "turbo_remote_decl_read_back_{}_{}",
        std::process::id(),
        pack::next_tmp_id()
    ));
    let _ = fs::remove_dir_all(&dir);
    let mut store = TurboStore::open(Some(&dir.join("store")))?;
    let split = split_lean_source(
        "namespace RB\ntheorem landed : True := True.intro\nend RB\n",
        &[],
    );
    let shard = split
        .shards
        .iter()
        .find(|s| s.decl_name() == "RB.landed")
        .expect("fixture: the split names its shard by namespace");
    let kth = "5".repeat(64);
    let other_kth = "6".repeat(64);
    let tc = "leanprover/lean4:v4.36.0";
    let subject = dir.join("ReadBack.lean");
    // The publish both arms make: the plain key, a receipt naming the shard's decl.
    let publish = |store: &mut TurboStore, key: &str| -> Result<()> {
        let receipt = make_attested_shard_receipt_bytes(
            shard.decl_name(),
            &shard.prefix_env_hash,
            &shard.stmt_hash,
            &shard.proof_hash,
            db::now_unix(),
            Some(&kth),
        )?;
        store.batch_publish_theorem_shards(
            tc,
            "trusted",
            &[(key.to_string(), shard.decl_name().to_string(), receipt, 1)],
        )
    };
    let outcome = |store: &TurboStore, key: &str, kth: &str, degraded: bool| {
        remote_decl_receipts_outcome(store, shard, key, kth, degraded, &subject)
    };
    assert_eq!(
        outcome(&store, "unpublished-key", &kth, false),
        (false, Partial),
        "a key with no row is not a stored receipt"
    );
    publish(&mut store, "landed-key")?;
    assert_eq!(
        outcome(&store, "landed-key", &kth, false),
        (true, Stored),
        "control: the row the publish left reads back as stored"
    );
    assert_eq!(
        outcome(&store, "landed-key", &other_kth, false),
        (false, Partial),
        "a row whose receipt records another type hash is one the lookup re-verifies"
    );
    assert_eq!(
        outcome(&store, "landed-key", &kth, true),
        (false, SkippedDegraded),
        "a degrade decides before the read-back"
    );
    publish(&mut store, &pack::client_attested_receipt_key("attested-only-key"))?;
    assert!(
        store.has_theorem_shard(&pack::client_attested_receipt_key("attested-only-key")),
        "fixture: the attested-form row landed"
    );
    assert_eq!(
        outcome(&store, "attested-only-key", &kth, false),
        (false, Partial),
        "the arms write the plain key, so only that form counts"
    );
    let marked_key =
        marked_test_key(crate::lake_build::DegradeReason::InvalidProjectLibDirs.as_str());
    publish(&mut store, &marked_key)?;
    assert!(
        !store.has_theorem_shard(&marked_key),
        "fixture: the entrance refused the marked key"
    );
    assert_eq!(
        outcome(&store, &marked_key, &kth, false),
        (false, Partial),
        "a binding that missed the marker still reads what landed, which is nothing"
    );
    drop(store);
    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

/// A row an older binary wrote carries only the degraded flag and no recorded reason; the
/// summary still names the cause, off the shards' marked keys (the store-enforced carrier).
/// A split this binary builds records its reason, and the field and the keys agree.
#[test]
fn split_degrade_reason_reads_a_legacy_flag_only_row_off_its_keys() -> Result<()> {
    let src = "theorem a : True := trivial\ntheorem b : True := trivial\n";
    let reason = crate::lake_build::DegradeReason::InvalidProjectLibDirs.as_str();
    let fresh = split_lean_source(src, &[marked_test_key(reason)]);
    assert!(!fresh.shards.is_empty(), "fixture: the source must split into shards");
    assert_eq!(split_degrade_reason(&fresh), Some(reason), "control: a fresh split");
    let mut row = serde_json::to_value(&fresh)?;
    let obj = row.as_object_mut().expect("a split serializes as an object");
    obj.remove("deps_degrade_reason");
    obj.insert("deps_degraded".to_string(), serde_json::Value::Bool(true));
    let legacy: splitter::SplitResult = serde_json::from_value(row)?;
    assert!(legacy.deps_degraded(), "a flag-only row still reads degraded");
    assert_eq!(legacy.deps_degrade_reason(), None, "fixture: no recorded reason");
    assert_eq!(
        split_degrade_reason(&legacy),
        Some(reason),
        "a flag-only row must still name its cause off its marked keys"
    );
    Ok(())
}

/// The single-class owed-first rule, all eight cells, with the arm each stands for:
/// nothing owed reads true whatever the env; a policy gate dominates a degrade (a hygiene
/// deferral, the kernel-audit arm, a sorry-bearing `--decl`), and reads false because the
/// next run verifies again; only an owed, storable publish the degrade skipped reads
/// skipped.
#[test]
fn receipts_outcome_is_owed_first_then_policy_then_degrade() {
    use ReceiptsPersistence::{NotDue, SkippedDegraded, Stored};
    for ((owed, policy_stores, degraded), want) in [
        ((false, false, false), (true, NotDue)),
        ((false, true, false), (true, NotDue)),
        ((false, true, true), (true, NotDue)),
        ((false, false, true), (true, NotDue)),
        ((true, false, false), (false, NotDue)),
        ((true, false, true), (false, NotDue)),
        ((true, true, true), (false, SkippedDegraded)),
        ((true, true, false), (true, Stored)),
    ] {
        assert_eq!(
            receipts_outcome(owed, policy_stores, degraded),
            want,
            "owed={owed} policy_stores={policy_stores} degraded={degraded}"
        );
    }
}

/// The two-class storable/policy core the outcome rules delegate to, all eight cells:
/// `receipts_outcome` folds an arm's one class into it, and `receipts_outcome_by_classes`,
/// the rule the sharded modulo-sorry arm reports by, falls back to it when it has no
/// uncertified verify to report. A degrade decides whenever a storable verify was skipped,
/// even beside policy verifies; a policy verify otherwise reads (false, not_due), even
/// beside stored storable ones, because the next run verifies it again.
#[test]
fn receipts_outcome_by_class_lets_a_degrade_blame_only_the_storable_class() {
    use ReceiptsPersistence::{NotDue, SkippedDegraded, Stored};
    for ((storable, policy, degraded), want) in [
        ((false, false, false), (true, NotDue)),
        ((false, false, true), (true, NotDue)),
        ((false, true, false), (false, NotDue)),
        ((false, true, true), (false, NotDue)),
        ((true, false, false), (true, Stored)),
        ((true, false, true), (false, SkippedDegraded)),
        ((true, true, false), (false, NotDue)),
        ((true, true, true), (false, SkippedDegraded)),
    ] {
        assert_eq!(
            receipts_outcome_by_class(storable, policy, degraded),
            want,
            "storable={storable} policy={policy} degraded={degraded}"
        );
    }
}

/// The after-publish rule, all sixteen cells: a verify the gate expected to store that left
/// no row the next run's lookup serves turns only the gate's `stored` into `partial`, and
/// leaves every state that already claims no store as it was. The whole-file shard loop, the
/// `--decl` CAS path, the parallel arm and the sharded modulo-sorry arm report by it, and the
/// whole-file arm over its keyed shards (`whole_file_receipts_outcome`). This is coverage of
/// the predicate alone, so it makes no red-first claim. The flag itself is driven by a receipt
/// minted with no kernel type hash through the publish helpers of the parallel and sharded
/// modulo-sorry arms (`parallel_deferral_reads_partial_for_a_receipt_with_no_kernel_type_hash`,
/// `parallel_batch_reads_partial_for_a_receipt_with_no_kernel_type_hash`,
/// `sharded_modulo_arm_reads_partial_for_a_clean_receipt_with_no_kernel_type_hash`); the
/// whole-file arm publishes no such receipt
/// (`whole_file_arm_reads_policy_for_a_shard_its_lookup_can_never_serve`). Only its lease and
/// empty-write causes are belts no cell drives (only a degrade-marked key goes without a lease
/// or writes nothing, and both lease-publishing arms skip their publishes on a degrade); for
/// those causes these cells are green by design.
#[test]
fn receipts_outcome_after_publish_turns_only_an_unbacked_store_into_partial() {
    for owed in [false, true] {
        for policy_stores in [false, true] {
            for degraded in [false, true] {
                let gate = receipts_outcome(owed, policy_stores, degraded);
                assert_eq!(
                    receipts_outcome_after_publish(owed, policy_stores, degraded, false),
                    gate,
                    "every publish landed: the gate's state stands (owed={owed} policy_stores={policy_stores} degraded={degraded})"
                );
                let want = if gate == (true, ReceiptsPersistence::Stored) {
                    (false, ReceiptsPersistence::Partial)
                } else {
                    gate
                };
                assert_eq!(
                    receipts_outcome_after_publish(owed, policy_stores, degraded, true),
                    want,
                    "a publish left no row (owed={owed} policy_stores={policy_stores} degraded={degraded})"
                );
            }
        }
    }
    assert_eq!(
        receipts_outcome_after_publish(true, true, false, true),
        (false, ReceiptsPersistence::Partial),
        "the one cell the flag moves, spelled out"
    );
    assert_eq!(
        receipts_outcome_after_publish(true, true, true, true),
        (false, ReceiptsPersistence::SkippedDegraded),
        "a degrade still decides first, spelled out"
    );
}

/// The whole-file arm's stored answer, all thirty-two cells. Over keyed verifies alone it is
/// the after-publish rule, so a file whose lookup has its hashes reads as before. A hashless
/// verify (a shard the lookup has no kernel type hash for, so no run of the arm can serve it)
/// is the policy class on every env: (false, not_due). The arm once read it as `partial` on
/// every warm run, or as `skipped_degraded` under a degrade that blocked nothing it would
/// have stored. A keyed verify beside it (no input mixes the two today: the hashes come for every
/// shard of a file or for none) still lets a degrade decide first.
#[test]
fn whole_file_receipts_outcome_classes_a_hashless_verify_as_policy() {
    use super::single_file::whole_file_receipts_outcome;
    use ReceiptsPersistence::{NotDue, SkippedDegraded};
    for clean in [false, true] {
        for degraded in [false, true] {
            for left in [false, true] {
                for keyed in [false, true] {
                    assert_eq!(
                        whole_file_receipts_outcome(keyed, false, clean, degraded, left),
                        receipts_outcome_after_publish(keyed, clean, degraded, left),
                        "keyed verifies alone keep the after-publish rule (keyed={keyed} clean={clean} degraded={degraded} left={left})"
                    );
                }
                assert_eq!(
                    whole_file_receipts_outcome(false, true, clean, degraded, left),
                    (false, NotDue),
                    "a hashless verify is the policy class (clean={clean} degraded={degraded} left={left})"
                );
                let mixed = if clean && degraded {
                    (false, SkippedDegraded)
                } else {
                    (false, NotDue)
                };
                assert_eq!(
                    whole_file_receipts_outcome(true, true, clean, degraded, left),
                    mixed,
                    "a keyed verify beside a hashless one (clean={clean} degraded={degraded} left={left})"
                );
            }
        }
    }
    assert_eq!(
        whole_file_receipts_outcome(false, true, true, false, true),
        (false, NotDue),
        "the cell the old fold read as `partial` on every warm run, spelled out"
    );
    assert_eq!(
        whole_file_receipts_outcome(false, false, true, true, false),
        (true, NotDue),
        "nothing owed reads true whatever the env, spelled out"
    );
}

/// The reason rides the skip only: a supplied reason reaches the JSON, the unknown-tag
/// belt fills in when the arm has none, and a policy gate over a degraded env names no
/// reason.
#[test]
fn note_receipts_outcome_names_a_reason_only_on_the_skip() {
    let subject = Path::new("Outcome.lean");
    let reason = crate::lake_build::DegradeReason::InvalidCallerLeanPath.as_str();
    let mut out = serde_json::json!({});
    assert!(!note_receipts_outcome(&mut out, true, true, true, Some(reason), subject));
    assert_receipts_fields(&out, false, "skipped_degraded");
    assert_eq!(out["degrade_reason"], reason);
    let mut out = serde_json::json!({});
    assert!(!note_receipts_outcome(&mut out, true, true, true, None, subject));
    assert_receipts_fields(&out, false, "skipped_degraded");
    assert_eq!(out["degrade_reason"], crate::lake_build::UNKNOWN_DEGRADE_REASON);
    let mut out = serde_json::json!({});
    assert!(!note_receipts_outcome(&mut out, true, false, true, Some("r"), subject));
    assert_receipts_fields(&out, false, "not_due");
    let mut out = serde_json::json!({});
    assert!(note_receipts_outcome(&mut out, false, true, true, Some("r"), subject));
    assert_receipts_fields(&out, true, "not_due");
}

/// A keyed remote arm's note reads the wire keys, never a split flag: a marker sitting
/// mid-key (the client-attested form) is found and its reason named, a marker whose
/// reason segment is no known tag still reads skipped and names the unknown tag, a
/// healthy batch whose read-back found every row reads stored, and one whose read-back
/// missed a row reads partial (a degrade still decides ahead of a shortfall).
#[test]
fn wire_receipts_note_derives_from_the_keys() {
    let subject = Path::new("Wire.lean");
    let item = |k: &str| pack::CheckShardBatchItem {
        shard_key: k.to_string(),
        decl_name: "W.t".to_string(),
        prefix_env_hash: String::new(),
        stmt_hash: String::new(),
        proof_hash: String::new(),
        expected_kernel_type_hash: None,
    };
    let mut out = serde_json::json!({});
    assert!(note_wire_receipts_persisted(&mut out, &[item("healthy-key")], 0, subject));
    assert_receipts_fields(&out, true, "stored");
    let healthy = [item("healthy-key"), item("other-healthy-key")];
    let mut out = serde_json::json!({});
    assert!(!note_wire_receipts_persisted(&mut out, &healthy, 1, subject));
    assert_receipts_fields(&out, false, "partial");
    let reason = crate::lake_build::DegradeReason::InvalidProjectLibDirs.as_str();
    let mid_string = pack::client_attested_receipt_key(&marked_test_key(reason));
    let items = [item("healthy-key"), item(&mid_string)];
    assert!(wire_items_degraded(&items));
    let mut out = serde_json::json!({});
    assert!(!note_wire_receipts_persisted(&mut out, &items, 1, subject));
    assert_receipts_fields(&out, false, "skipped_degraded");
    assert_eq!(out["degrade_reason"], reason);
    let foreign = [item(&marked_test_key(FOREIGN_DEGRADE_TAG))];
    let mut out = serde_json::json!({});
    assert!(!note_wire_receipts_persisted(&mut out, &foreign, 0, subject));
    assert_receipts_fields(&out, false, "skipped_degraded");
    assert_eq!(out["degrade_reason"], crate::lake_build::UNKNOWN_DEGRADE_REASON);
}

/// The directory summary's persistence JSON, driven through the fold and the shared note
/// exactly as both directory summaries call them: each case folds its sub-run summaries,
/// adds the shard-batch facts, and asserts the emitted fields.
#[test]
fn directory_receipts_note_emits_the_folded_truth() {
    use super::directory::{note_directory_receipts, ShardBatchFacts, WholeRunsPersistence};
    let subject = Path::new("Dir");
    let first = crate::lake_build::DegradeReason::InvalidCallerLeanPath.as_str();
    let second = crate::lake_build::DegradeReason::InvalidProjectLibDirs.as_str();
    let stored = serde_json::json!({
        "receipts_persisted": true, "receipts_persistence": "stored"
    });
    let nothing_owed = serde_json::json!({
        "receipts_persisted": true, "receipts_persistence": "not_due"
    });
    let policy = serde_json::json!({
        "receipts_persisted": false, "receipts_persistence": "not_due"
    });
    let skip = |reason: &str| {
        serde_json::json!({
            "receipts_persisted": false,
            "receipts_persistence": "skipped_degraded",
            "degrade_reason": reason
        })
    };
    // (sub-runs, deferred files, shard batch degraded + reason, unmirrored, batch stored)
    let note = |runs: &[&serde_json::Value],
                deferred: usize,
                batch_degraded: Option<&str>,
                unmirrored: usize,
                batch_stored: bool|
     -> serde_json::Value {
        let mut fold = WholeRunsPersistence::default();
        for r in runs {
            fold.absorb(r);
        }
        let mut out = serde_json::json!({});
        let receipts = note_directory_receipts(
            &mut out,
            &fold,
            deferred,
            ShardBatchFacts {
                degraded: batch_degraded.is_some(),
                reason: batch_degraded,
                unmirrored,
                stored: batch_stored,
            },
            subject,
        );
        assert_eq!(
            out["receipts_persisted"], receipts.persisted,
            "the bool returned is the bool written"
        );
        assert_eq!(
            out["policy_gated_unpersisted"], receipts.policy_gated_unpersisted,
            "the count returned is the count written"
        );
        out
    };

    // Nothing owed anywhere: true, not_due, no counts.
    let out = note(&[&nothing_owed], 0, None, 0, false);
    assert_receipts_fields(&out, true, "not_due");
    assert_eq!(out["policy_gated_unpersisted"], 0);
    assert!(out.get("remote_unmirrored").is_none());
    // A stored sub-run beside a nothing-owed one: stored.
    let out = note(&[&nothing_owed, &stored], 0, None, 0, false);
    assert_receipts_fields(&out, true, "stored");
    // The shard batch stored its misses: stored.
    let out = note(&[], 0, None, 0, true);
    assert_receipts_fields(&out, true, "stored");
    // A policy-gated sub-run beside stored work: the per-file signature, with the count.
    let out = note(&[&stored, &policy], 0, None, 0, true);
    assert_receipts_fields(&out, false, "not_due");
    assert_eq!(out["policy_gated_unpersisted"], 1);
    // A kernel-gate deferral counts the same way.
    let out = note(&[&stored], 2, None, 0, false);
    assert_receipts_fields(&out, false, "not_due");
    assert_eq!(out["policy_gated_unpersisted"], 2);
    // A remote shortfall alone flips the bool: partial, with its count.
    let out = note(&[], 0, None, 2, true);
    assert_receipts_fields(&out, false, "partial");
    assert_eq!(out["remote_unmirrored"], 2);
    // ... and it reads partial ahead of a policy-gated file.
    let out = note(&[&policy], 0, None, 3, true);
    assert_receipts_fields(&out, false, "partial");
    assert_eq!(out["remote_unmirrored"], 3);
    assert_eq!(out["policy_gated_unpersisted"], 1);
    // A sub-run's own partial (its remote verify left rows missing) makes the directory
    // partial beside stored work, with no shard-batch count to report.
    let partial_run = serde_json::json!({
        "receipts_persisted": false, "receipts_persistence": "partial"
    });
    let out = note(&[&stored, &partial_run], 0, None, 0, true);
    assert_receipts_fields(&out, false, "partial");
    assert!(out.get("remote_unmirrored").is_none());
    // A stored sub-run mixed with a later skip: the skip decides, with the FIRST reason a
    // sub-run carried, and a skip is never counted as policy.
    let out = note(&[&stored, &skip(first), &skip(second)], 0, None, 0, true);
    assert_receipts_fields(&out, false, "skipped_degraded");
    assert_eq!(out["degrade_reason"], first);
    assert_eq!(out["policy_gated_unpersisted"], 0);
    // A marked shard batch decides ahead of a remote shortfall, and its own reason is named
    // ahead of a sub-run's.
    let out = note(&[&skip(first)], 0, Some(second), 3, true);
    assert_receipts_fields(&out, false, "skipped_degraded");
    assert_eq!(out["degrade_reason"], second);
}

/// A sub-run summary with no persistence field broke the coverage rule: debug builds fail
/// on it (with the egress belt's own wording) rather than reading it as persisted (the
/// old fold's default).
#[cfg(debug_assertions)]
#[test]
#[should_panic(expected = "a check arm emitted a summary without its persistence fields")]
fn directory_fold_fails_on_a_summary_without_the_field() {
    super::directory::WholeRunsPersistence::default()
        .absorb(&serde_json::json!({ "status": "file_verified" }));
}

/// An illegal pair from a sub-run (here a skip claimed as persisted) broke the pairing
/// rule: debug builds fail on it rather than folding a guess.
#[cfg(debug_assertions)]
#[test]
#[should_panic(expected = "a sub-run summary carried an illegal persistence pair")]
fn directory_fold_fails_on_an_illegal_pair() {
    super::directory::WholeRunsPersistence::default().absorb(&serde_json::json!({
        "receipts_persisted": true, "receipts_persistence": "skipped_degraded"
    }));
}

/// The fold's pair reader, every legal pair and the broken ones: a missing field and an
/// illegal pair (a partial claimed as persisted among them) classify as `None`, which
/// `absorb` folds as partial in release builds (fail closed, never persisted).
#[test]
fn directory_fold_classifies_only_the_legal_per_file_pairs() {
    use super::directory::{sub_run_persistence, SubRunPersistence as P};
    for ((persisted, state), want) in [
        ((Some(true), Some("stored")), Some(P::Stored)),
        ((Some(true), Some("not_due")), Some(P::NothingOwed)),
        ((Some(false), Some("not_due")), Some(P::PolicyGated)),
        ((Some(false), Some("skipped_degraded")), Some(P::SkippedDegraded)),
        ((Some(false), Some("partial")), Some(P::Partial)),
        ((None, Some("stored")), None),
        ((Some(true), None), None),
        ((None, None), None),
        ((Some(false), Some("stored")), None),
        ((Some(true), Some("skipped_degraded")), None),
        ((Some(true), Some("partial")), None),
        ((Some(false), Some("unknown")), None),
    ] {
        assert_eq!(
            sub_run_persistence(persisted, state),
            want,
            "persisted={persisted:?} state={state:?}"
        );
    }
}

/// The release fold of an unreadable sub-run summary (`absorb_class(None, ..)`, the step
/// `absorb` takes once its debug belts are compiled out): it is counted as a contract
/// violation on its own flag, never as a sub-run's own partial and never as a degrade
/// skip, and the note reads partial with the count and no reason, even when the broken
/// summary carries a stray `degrade_reason` field. A real skip beside it still decides,
/// with its own reason.
#[test]
fn directory_fold_reads_an_unreadable_summary_as_partial_without_a_reason() {
    use super::directory::{
        note_directory_receipts, ShardBatchFacts, SubRunPersistence, WholeRunsPersistence,
    };
    let subject = Path::new("Dir");
    let broken = serde_json::json!({ "file": "Sub.lean", "degrade_reason": "stray" });
    let mut fold = WholeRunsPersistence::default();
    fold.absorb_class(None, &broken);
    assert_eq!(fold.contract_violations, 1);
    assert!(!fold.any_partial && !fold.skipped_degraded && fold.degrade_reason.is_none());
    let mut out = serde_json::json!({});
    assert!(!note_directory_receipts(&mut out, &fold, 0, ShardBatchFacts::default(), subject).persisted);
    assert_receipts_fields(&out, false, "partial");
    assert_eq!(out["contract_violations"], 1);
    assert!(out.get("degrade_reason").is_none());
    let reason = crate::lake_build::DegradeReason::InvalidProjectLibDirs.as_str();
    let skip = serde_json::json!({
        "receipts_persisted": false,
        "receipts_persistence": "skipped_degraded",
        "degrade_reason": reason
    });
    fold.absorb_class(Some(SubRunPersistence::SkippedDegraded), &skip);
    let mut out = serde_json::json!({});
    assert!(!note_directory_receipts(&mut out, &fold, 0, ShardBatchFacts::default(), subject).persisted);
    assert_receipts_fields(&out, false, "skipped_degraded");
    assert_eq!(out["degrade_reason"], reason);
}

/// The release-build path through `absorb` itself (its debug belts compiled out): an empty
/// summary, the bare shape a broken arm would emit, folds as a contract violation and the
/// note reads (false, partial) with no reason, never a degrade skip. It runs where the
/// tests are built without debug assertions: the CI test legs (`scripts/ci_rust_tests.py`
/// runs `cargo test --release`, and the release profile keeps Cargo's default of no debug
/// assertions). A default `cargo test` skips it; the two debug-only tests above cover the
/// same summaries there, as the panics the belts raise.
#[cfg(not(debug_assertions))]
#[test]
fn directory_fold_absorbs_an_empty_summary_in_release_as_a_contract_violation() {
    use super::directory::{note_directory_receipts, ShardBatchFacts, WholeRunsPersistence};
    let mut fold = WholeRunsPersistence::default();
    fold.absorb(&serde_json::json!({ "file": "Sub.lean" }));
    fold.absorb(&serde_json::json!({}));
    assert_eq!(fold.contract_violations, 2);
    assert!(!fold.skipped_degraded && !fold.any_partial && fold.degrade_reason.is_none());
    let mut out = serde_json::json!({});
    assert!(
        !note_directory_receipts(&mut out, &fold, 0, ShardBatchFacts::default(), Path::new("Dir"))
            .persisted
    );
    assert_receipts_fields(&out, false, "partial");
    assert_eq!(out["contract_violations"], 2);
    assert!(out.get("degrade_reason").is_none());
}

/// A degraded shard batch whose arm handed the note no reason still names one: the first
/// reason a skipped sub-run carried when there is one, and the unknown-reason text
/// otherwise, so a skip never reaches the summary without its reason field.
#[test]
fn directory_note_names_a_reason_for_a_degraded_batch_with_none() {
    use super::directory::{
        note_directory_receipts, ShardBatchFacts, SubRunPersistence, WholeRunsPersistence,
    };
    let subject = Path::new("Dir");
    let degraded_batch = ShardBatchFacts {
        degraded: true,
        ..ShardBatchFacts::default()
    };
    let fold = WholeRunsPersistence::default();
    let mut out = serde_json::json!({});
    assert!(!note_directory_receipts(&mut out, &fold, 0, degraded_batch, subject).persisted);
    assert_receipts_fields(&out, false, "skipped_degraded");
    assert_eq!(out["degrade_reason"], crate::lake_build::UNKNOWN_DEGRADE_REASON);
    let reason = crate::lake_build::DegradeReason::InvalidProjectLibDirs.as_str();
    let mut fold = WholeRunsPersistence::default();
    fold.absorb_class(
        Some(SubRunPersistence::SkippedDegraded),
        &serde_json::json!({
            "receipts_persisted": false,
            "receipts_persistence": "skipped_degraded",
            "degrade_reason": reason
        }),
    );
    let mut out = serde_json::json!({});
    assert!(!note_directory_receipts(&mut out, &fold, 0, degraded_batch, subject).persisted);
    assert_eq!(out["degrade_reason"], reason, "the sub-run's reason stands in for the batch's");
}

/// A marker whose reason tag this build does not know is decided degraded on every side
/// that decides on the marker, because each side reads the one marker fold and the fold
/// detects the marker, not the tag: the key predicate, the list fold (which labels it the
/// unknown reason), the untrusted-cut key (which keeps the marker through its hash), the
/// remote entrance the file, `--decl` and directory arms share, and the directory note
/// (which reads a degraded batch as skipped even when the batch stored rows). There is no
/// separate label rule to drift from the decision. Control: a clean list reads healthy on
/// every side.
#[test]
fn a_foreign_tagged_degrade_marker_is_decided_degraded() {
    use super::directory::{
        directory_remote, note_directory_receipts, DirectoryRemote, ShardBatchFacts,
        WholeRunsPersistence,
    };
    use crate::lake_build::{
        degrade_reason_in, key_carries_degrade, list_degrade_reason, INVALID_SEARCH_DIRS_PREFIX,
        UNKNOWN_DEGRADE_REASON,
    };
    let foreign = format!("{INVALID_SEARCH_DIRS_PREFIX}:test_reason:feed-1:call0");
    let clean = vec!["abc123".to_string()];
    let marked = vec!["abc123".to_string(), foreign.clone()];
    assert!(key_carries_degrade(&foreign), "the key predicate detects the marker: {foreign}");
    assert!(!key_carries_degrade(&clean[0]), "control: a clean key carries no marker");
    assert_eq!(list_degrade_reason(&marked), Some(UNKNOWN_DEGRADE_REASON));
    assert_eq!(list_degrade_reason(&clean), None, "control: a clean list names no reason");
    let cut = untrusted_cut_store_key("tc", &marked, "env", "step", "src");
    assert!(key_carries_degrade(&cut), "the cut key keeps the marker: {cut}");
    assert_eq!(degrade_reason_in(&cut), Some(UNKNOWN_DEGRADE_REASON));
    let clean_cut = untrusted_cut_store_key("tc", &clean, "env", "step", "src");
    assert!(!key_carries_degrade(&clean_cut), "control: {clean_cut}");
    let url = "http://127.0.0.1:1";
    let degraded = degrade_reason_in(&foreign).is_some();
    assert_eq!(remote_entrance(Some(url), degraded), RemoteEntrance::DeclinedForDegrade);
    assert_eq!(
        directory_remote(Some(url), degraded, ""),
        DirectoryRemote::DeclinedForDegrade,
        "the directory declines a foreign-tagged batch the same way"
    );
    assert_eq!(
        remote_entrance(Some(url), degrade_reason_in(&clean[0]).is_some()),
        RemoteEntrance::Send(url),
        "control: a clean key goes to the remote"
    );
    let batch = ShardBatchFacts {
        degraded,
        reason: list_degrade_reason(&marked),
        unmirrored: 0,
        stored: true,
    };
    let fold = WholeRunsPersistence::default();
    let mut out = serde_json::json!({});
    let receipts = note_directory_receipts(&mut out, &fold, 0, batch, Path::new("Dir"));
    assert!(!receipts.persisted && receipts.shortfall, "{out}");
    assert_receipts_fields(&out, false, "skipped_degraded");
    assert_eq!(out["degrade_reason"], UNKNOWN_DEGRADE_REASON);
}

/// The zero-miss directory path's human line, read off the same fold and note bool its
/// JSON carries: a sub-run shortfall (`partial`) says "NOT all persisted" whether or not
/// the run verified anything, and never "all cached"; a degrade skip says the same; a
/// policy-gated file or a deferral keeps the plain verified line; only a run that verified
/// nothing and owed nothing says "all cached".
#[test]
fn directory_zero_miss_line_honors_the_persistence_note() {
    use super::directory::{
        note_directory_receipts, zero_miss_line, ShardBatchFacts, SubRunPersistence,
        WholeRunsPersistence, ZeroMissLine,
    };
    let subject = Path::new("Dir");
    let empty = serde_json::json!({});
    let cases = [
        (SubRunPersistence::NothingOwed, 0, 0, ZeroMissLine::AllCached),
        (SubRunPersistence::Partial, 1, 0, ZeroMissLine::NotAllPersisted),
        (SubRunPersistence::Partial, 0, 0, ZeroMissLine::NotAllPersisted),
        (SubRunPersistence::SkippedDegraded, 1, 0, ZeroMissLine::NotAllPersisted),
        (SubRunPersistence::PolicyGated, 1, 0, ZeroMissLine::Verified),
        (SubRunPersistence::NothingOwed, 0, 1, ZeroMissLine::Verified),
        (SubRunPersistence::Stored, 2, 0, ZeroMissLine::Verified),
    ];
    for (run, whole_misses, deferred, want) in cases {
        let label = format!("{run:?}");
        let mut fold = WholeRunsPersistence::default();
        fold.absorb_class(Some(run), &empty);
        let mut out = serde_json::json!({});
        let receipts = note_directory_receipts(
            &mut out,
            &fold,
            deferred,
            ShardBatchFacts::default(),
            subject,
        );
        assert_eq!(
            zero_miss_line(whole_misses, deferred, &receipts),
            want,
            "run={label} whole_misses={whole_misses} deferred={deferred} receipts={receipts:?}"
        );
    }
    // A summary the fold could not read is a shortfall on the line too, though it is
    // counted on its own flag rather than as a sub-run's partial.
    let mut fold = WholeRunsPersistence::default();
    fold.absorb_class(None, &empty);
    let mut out = serde_json::json!({});
    let receipts =
        note_directory_receipts(&mut out, &fold, 0, ShardBatchFacts::default(), subject);
    assert_eq!(zero_miss_line(1, 0, &receipts), ZeroMissLine::NotAllPersisted);
}

/// The zero-miss JSON status reads the same decision as the human line. A sub-run shortfall
/// on a run with no whole-file misses and no deferral, where the status used to say every
/// shard was cached beside receipts read as not persisted, reads "file_verified"; only the
/// all-cached line reads "all_shards_cached"; a sorry run keeps its own status.
#[test]
fn directory_zero_miss_status_follows_the_line() {
    use super::directory::{
        note_directory_receipts, zero_miss_line, zero_miss_status, ShardBatchFacts,
        SubRunPersistence, WholeRunsPersistence,
    };
    let subject = Path::new("Dir");
    let empty = serde_json::json!({});
    for (run, want) in [
        (SubRunPersistence::NothingOwed, "all_shards_cached"),
        (SubRunPersistence::Partial, "file_verified"),
        (SubRunPersistence::SkippedDegraded, "file_verified"),
    ] {
        let label = format!("{run:?}");
        let mut fold = WholeRunsPersistence::default();
        fold.absorb_class(Some(run), &empty);
        let mut out = serde_json::json!({});
        let receipts =
            note_directory_receipts(&mut out, &fold, 0, ShardBatchFacts::default(), subject);
        let line = zero_miss_line(0, 0, &receipts);
        assert_eq!(zero_miss_status(false, &line), want, "run={label} receipts={receipts:?}");
        assert_eq!(zero_miss_status(true, &line), "verified_modulo_sorry", "run={label}");
    }
}

/// The words both directory paths print beside their verifies, read off the note: a
/// policy-gated file alone (a sorry file, or a kernel-gate deferral) makes the summary's
/// bool false but is no shortfall, so the miss-path word stays "cached" and the
/// modulo-sorry line adds nothing (the re-verify line names those files); a degrade skip,
/// a remote or sub-run shortfall, or an unreadable sub-run summary is a shortfall on both.
#[test]
fn directory_line_words_name_only_a_real_shortfall() {
    use super::directory::{
        note_directory_receipts, DirectoryReceipts, ShardBatchFacts, SubRunPersistence,
        WholeRunsPersistence,
    };
    let subject = Path::new("Dir");
    let empty = serde_json::json!({});
    let stored_batch = ShardBatchFacts {
        stored: true,
        ..ShardBatchFacts::default()
    };
    let note = |runs: Vec<Option<SubRunPersistence>>,
                deferred: usize,
                batch: ShardBatchFacts<'_>|
     -> DirectoryReceipts {
        let mut fold = WholeRunsPersistence::default();
        for run in runs {
            fold.absorb_class(run, &empty);
        }
        note_directory_receipts(&mut serde_json::json!({}), &fold, deferred, batch, subject)
    };
    let reason = crate::lake_build::DegradeReason::InvalidProjectLibDirs.as_str();
    let cases: [(&str, DirectoryReceipts, bool); 8] = [
        ("stored batch", note(vec![], 0, stored_batch), false),
        (
            "sorry file beside a stored batch",
            note(vec![Some(SubRunPersistence::PolicyGated)], 0, stored_batch),
            false,
        ),
        ("kernel-gate deferral beside a stored batch", note(vec![], 2, stored_batch), false),
        (
            "sub-run partial",
            note(vec![Some(SubRunPersistence::Partial)], 0, stored_batch),
            true,
        ),
        (
            "sub-run degrade skip",
            note(vec![Some(SubRunPersistence::SkippedDegraded)], 0, stored_batch),
            true,
        ),
        ("unreadable sub-run summary", note(vec![None], 0, stored_batch), true),
        (
            "degraded batch",
            note(
                vec![],
                0,
                ShardBatchFacts {
                    degraded: true,
                    reason: Some(reason),
                    ..stored_batch
                },
            ),
            true,
        ),
        (
            "remote shortfall",
            note(
                vec![],
                0,
                ShardBatchFacts {
                    unmirrored: 3,
                    ..ShardBatchFacts::default()
                },
            ),
            true,
        ),
    ];
    for (label, receipts, shortfall) in cases {
        assert_eq!(receipts.shortfall, shortfall, "{label}: {receipts:?}");
        assert_eq!(
            receipts.misses_word(),
            if shortfall { "NOT all persisted" } else { "cached" },
            "{label}: the miss-path word"
        );
        assert_eq!(
            receipts.shortfall_clause(),
            if shortfall { ", NOT all persisted" } else { "" },
            "{label}: the modulo-sorry clause"
        );
    }
    // The policy-gated cases still read false on the summary's bool: the word follows the
    // shortfall, not the bool.
    let policy = note(vec![Some(SubRunPersistence::PolicyGated)], 0, stored_batch);
    assert!(!policy.persisted);
    assert_eq!(policy.policy_gated_unpersisted, 1);
}

/// A summary noted twice keeps no reason beside a state other than the skipped one: a
/// skip's reason is dropped when a later note writes another state, and a later skip
/// writes its own.
#[test]
fn receipts_renote_drops_a_stale_degrade_reason() {
    let subject = Path::new("Sub.lean");
    let reason = crate::lake_build::DegradeReason::InvalidProjectLibDirs.as_str();
    let mut out = serde_json::json!({});
    super::note_receipts_persisted(
        &mut out,
        false,
        super::ReceiptsPersistence::SkippedDegraded,
        Some(reason),
        subject,
    );
    assert_eq!(out["degrade_reason"], reason);
    super::note_receipts_persisted(
        &mut out,
        false,
        super::ReceiptsPersistence::Partial,
        None,
        subject,
    );
    assert_receipts_fields(&out, false, "partial");
    assert!(out.get("degrade_reason").is_none(), "stale reason kept: {out}");
    super::note_receipts_persisted(
        &mut out,
        false,
        super::ReceiptsPersistence::SkippedDegraded,
        Some(reason),
        subject,
    );
    assert_eq!(out["degrade_reason"], reason);
}

/// The `--emit-olean` con-leche fallback's re-note: a summary the verifier wrote as
/// stored reads (false, partial) once the fallback published any shard under the standard
/// keys, which a repeat con-leche run does not read; a fallback that published nothing
/// leaves the summary as it was, and so does a summary already reading a degrade skip.
#[test]
fn con_leche_fallback_reports_standard_keyed_receipts_as_not_persisted() {
    let subject = Path::new("Sub.lean");
    let stored = || {
        serde_json::json!({
            "receipts_persisted": true, "receipts_persistence": "stored"
        })
    };
    let mut out = stored();
    super::note_con_leche_fallback_receipts(&mut out, 2, subject);
    assert_receipts_fields(&out, false, "partial");
    let mut out = stored();
    super::note_con_leche_fallback_receipts(&mut out, 0, subject);
    assert_receipts_fields(&out, true, "stored");
    let reason = crate::lake_build::DegradeReason::InvalidProjectLibDirs.as_str();
    let mut out = serde_json::json!({});
    super::note_receipts_persisted(
        &mut out,
        false,
        super::ReceiptsPersistence::SkippedDegraded,
        Some(reason),
        subject,
    );
    super::note_con_leche_fallback_receipts(&mut out, 2, subject);
    assert_receipts_fields(&out, false, "skipped_degraded");
    assert_eq!(out["degrade_reason"], reason);
}

#[test]
fn declaration_identity_rejects_mislabeled_shards_and_unavailable_elaboration() {
    let dir = session_fixture_root().join(format!(
        "turbo_identity_guard_{}",
        crate::pack::next_tmp_id()
    ));
    fs::create_dir_all(&dir).unwrap();
    fs::write(dir.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
    let file = dir.join("Identity.lean");
    let src = "namespace A\ntheorem same : True := True.intro\nend A\nnamespace B\ntheorem same (n : Nat) : n = n + 1 := by rfl\nend B\n";
    let split = split_lean_source(src, &[]);
    let mut shard = split.shards[1].clone();
    confirm_decl_identity(src, &shard, &dir, &file).unwrap();
    shard.qualified_name = "A.same".into();
    let error = format!(
        "{:#}",
        confirm_decl_identity(src, &shard, &dir, &file).unwrap_err()
    );
    assert!(error.contains("identity unconfirmed"), "{error}");
    assert!(error.contains("B.same"), "{error}");
    let invalid = "namespace B\ndef broken : Nat := noSuchConstant\ntheorem same : True := True.intro\nend B\n";
    let split = split_lean_source(invalid, &[]);
    assert!(confirm_decl_identity(invalid, &split.shards[0], &dir, &file).is_err());
    // The checked source controls the compiler's stdout and exit code: forging the old
    // marker and exiting 0 before any `.olean` exists must not confirm an identity.
    let spoof = "import Lean\nopen Lean Elab Command in\nrun_cmd do\n  let f ← getFileName\n  IO.println s!\"TURBO_IDENTITY_0 A.same {f}\"\n  (IO.Process.exit 0 : IO Unit)\nnamespace A\ntheorem same : True := True.intro\nend A\n";
    // Dynamic namespaces are invisible to the splitter, which labels this `A.same`;
    // Lean declares `B.A.same`.
    let dynamic = "import Lean\nrun_cmd Lean.Elab.Command.elabCommand (← `(namespace $(Lean.mkIdent `B)))\ntheorem A.same (n : Nat) : n = n + 1 := by rfl\n";
    for src in [spoof, dynamic] {
        let split = split_lean_source(src, &[]);
        let shard = &split.shards[0];
        assert_eq!(shard.decl_name(), "A.same");
        let error = format!(
            "{:#}",
            confirm_decl_identity(src, shard, &dir, &file).unwrap_err()
        );
        assert!(error.contains("identity unconfirmed"), "{error}");
        let reason = if src == spoof {
            "produced no `.olean`"
        } else {
            "declares [\"B.A.same\"]"
        };
        assert!(error.contains(reason), "{error}");
    }
    assert!(fs::read_dir(&dir).unwrap().all(|e| !e
        .unwrap()
        .file_name()
        .to_string_lossy()
        .contains("identity")));
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn identity_probe_scratch_never_reuses_existing_entries() {
    let base = session_fixture_root().join(format!("turbo_scratch_{}", crate::pack::next_tmp_id()));
    fs::create_dir_all(&base).unwrap();
    // A colliding nonce must fail instead of adopting or clearing someone else's dir.
    let taken = base.join("turbo_identity_collide");
    fs::create_dir(&taken).unwrap();
    fs::write(taken.join("keep.lean"), "victim").unwrap();
    assert!(
        PrivateScratchDir::create_with_nonce(&base, "turbo_identity", "collide".into()).is_err()
    );
    assert_eq!(
        fs::read_to_string(taken.join("keep.lean")).unwrap(),
        "victim"
    );
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink(&taken, base.join("turbo_identity_link")).unwrap();
        assert!(
            PrivateScratchDir::create_with_nonce(&base, "turbo_identity", "link".into()).is_err()
        );
        std::os::unix::fs::symlink(taken.join("keep.lean"), base.join("probe.lean")).unwrap();
        assert!(create_private_file(&base.join("probe.lean"), b"clobber").is_err());
    }
    // Neither an existing file nor a symlink to one is ever written through.
    assert!(create_private_file(&taken.join("keep.lean"), b"clobber").is_err());
    assert_eq!(
        fs::read_to_string(taken.join("keep.lean")).unwrap(),
        "victim"
    );
    let scratch = PrivateScratchDir::create(&base, "turbo_identity").unwrap();
    let path = scratch.path.clone();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        assert_eq!(
            fs::metadata(&path).unwrap().permissions().mode() & 0o777,
            0o700
        );
    }
    create_private_file(&path.join("probe.lean"), b"ok").unwrap();
    scratch.remove().unwrap();
    assert!(!path.exists());
    fs::remove_dir_all(base).unwrap();
}

#[test]
fn test_extract_mismatch_diagnostics_parses_rhs_and_numeric_delta() {
    let sample_err = "\
<zygote-decl>:42:4: error: type mismatch
  h_pc_step
has type
  sym_78.pc = 1138 : Prop
but is expected to have type
  sym_78.pc = 1152 : Prop
";
    let diags = extract_mismatch_diagnostics(sample_err);
    assert_eq!(diags.len(), 1);
    assert_eq!(diags[0]["term"], "h_pc_step");
    assert_eq!(diags[0]["inferred_rhs"], "1138");
    assert_eq!(diags[0]["expected_rhs"], "1152");
    assert_eq!(diags[0]["numeric_delta"], 14);
}

#[test]
fn test_verify_subshards_out_of_core_disk_checkpoint_resume() {
    let tmp_dir = session_fixture_root().join(format!(
        "turbo_ooc_subshards_test_{}",
        crate::pack::next_tmp_id()
    ));
    let _ = fs::remove_dir_all(&tmp_dir);
    fs::create_dir_all(&tmp_dir).unwrap();
    let mut store = TurboStore::open(Some(&tmp_dir)).unwrap();
    let toolchain = "leanprover/lean4:v4.36.0";
    let (env_vars, lean_bin) =
        crate::pack::resolve_server_lean_env_and_bin(&store, toolchain, "").unwrap();
    if !lean_bin.exists() && Command::new(&lean_bin).arg("--version").output().is_err() {
        let _ = fs::remove_dir_all(&tmp_dir);
        return;
    }
    // Worker compilation is fixture setup, before any request deadline starts.
    crate::zygote::ensure_zygote_binary(&store, &lean_bin, &env_vars).unwrap();

    let prefix_src = "namespace OutOfCoreFission\ndef doubleNat (n : Nat) : Nat := n + n\n";
    let step0 = (
        "cut_step_0".to_string(),
        "ooc_subshard_key_step_0".to_string(),
        "theorem cut_step_0 (n : Nat) : doubleNat n = n + n := rfl\n".to_string(),
    );
    let step1 = (
        "cut_step_1".to_string(),
        "ooc_subshard_key_step_1".to_string(),
        "theorem cut_step_1 : doubleNat 3 = 6 := rfl\n".to_string(),
    );
    let step2 = (
        "cut_step_2".to_string(),
        "ooc_subshard_key_step_2".to_string(),
        "theorem cut_step_2 (a : Nat) : doubleNat a + 0 = a + a := by\n  simp [doubleNat]\n"
            .to_string(),
    );

    let (hits1, verified1) = verify_subshards_out_of_core(
        &mut store,
        toolchain,
        "",
        &env_vars,
        &lean_bin,
        prefix_src,
        &[step0.clone(), step1.clone()],
    )
    .unwrap();
    assert_eq!((hits1, verified1), (0, 2));
    assert!(
        store.has_theorem_shard(&step0.1)
            && store.has_theorem_shard(&step1.1)
            && !store.has_theorem_shard(&step2.1)
    );

    let (hits2, verified2) = verify_subshards_out_of_core(
        &mut store,
        toolchain,
        "",
        &env_vars,
        &lean_bin,
        prefix_src,
        &[step0, step1, step2.clone()],
    )
    .unwrap();
    assert_eq!((hits2, verified2), (2, 1));
    assert!(store.has_theorem_shard(&step2.1));
    let _ = fs::remove_dir_all(&tmp_dir);
}

const CUTS_TOOLCHAIN: &str = "leanprover/lean4:v4.36.0";
const CUTS_PREFIX: &str = "namespace UntrustedCuts\ndef doubleNat (n : Nat) : Nat := n + n\n";
/// A reason tag OUTSIDE `KNOWN_DEGRADE_REASONS`, on purpose and shared by every test here
/// that needs one: detection is the marker alone (structural), so a foreign tag must still
/// mark the derived key and be refused by the store's gates — these tests prove the gates
/// never key on the tag text. The reason parse names such a tag `unknown_degrade_reason`.
const FOREIGN_DEGRADE_TAG: &str = "no-usable-search-dirs";

/// The foreign tag must stay foreign, or the tests that use it stop testing that the
/// refusal is structural: it is a plausible real tag name, so a future variant could take
/// it. This fails the day the allowlist admits it.
#[test]
fn foreign_degrade_tag_stays_outside_the_allowlist() {
    assert!(
        !crate::lake_build::KNOWN_DEGRADE_REASONS.contains(&FOREIGN_DEGRADE_TAG),
        "FOREIGN_DEGRADE_TAG must stay outside the allowlist or these tests stop testing foreignness"
    );
    assert!(crate::lake_build::DegradeReason::from_tag(FOREIGN_DEGRADE_TAG).is_none());
}
const CUTS_SIGNATURE: &str =
    "theorem pair_double (a b : Nat) : doubleNat a + doubleNat b = (a + b) + (a + b)";
const EQ_A: &str = "doubleNat a = a + a";
const EQ_B: &str = "doubleNat b = b + b";

/// One shard, `theorem <label> (a b : Nat)<hyps> : <goal> := <proof>`.
fn cut(label: &str, hyps: &str, goal: &str, proof: &str) -> (String, String) {
    let source = format!("theorem {label} (a b : Nat){hyps} : {goal} := {proof}");
    (label.to_string(), source)
}

fn hyp(equation: &str, n: u8) -> String {
    format!(" (h{n} : {equation})")
}

/// Two cuts and a conclusion in the promoted-hypothesis shape `fission_theorem_have_blocks` emits,
/// under distinct names so that one environment can hold the whole chain.
fn honest_cuts() -> Vec<(String, String)> {
    let goal = "doubleNat a + doubleNat b = (a + b) + (a + b)";
    vec![
        cut("cut_0", "", EQ_A, "rfl"),
        cut("cut_1", &hyp(EQ_A, 0), EQ_B, "rfl"),
        cut("concl", &(hyp(EQ_A, 0) + &hyp(EQ_B, 1)), goal, "by omega"),
    ]
}

/// The honest set with the shard at `index` replaced.
fn with_shard(index: usize, shard: (String, String)) -> Vec<(String, String)> {
    let mut shards = honest_cuts();
    shards[index] = shard;
    shards
}

/// The lock of the tests that edit process-wide environment variables (toolchain roots, the policy
/// lists a receipt key binds). A test holds it where such an edit would change a key mid-test.
fn env_lock() -> std::sync::MutexGuard<'static, ()> {
    let lock = crate::pack::tests::env_test_lock();
    lock.lock().unwrap_or_else(|e| e.into_inner())
}

/// A scratch store and project over the real toolchain, removed on drop.
struct CutsFixture {
    dir: PathBuf,
    store: TurboStore,
    env_vars: HashMap<String, String>,
    lean_bin: PathBuf,
    /// The statement under verification; a test may point these at another one.
    prefix: String,
    signature: String,
    name: String,
}

impl CutsFixture {
    /// `None`, after saying so, without a Lean toolchain or the working `bwrap` that the sandboxed
    /// identity probe fails closed without.
    fn open(tag: &str) -> Option<Self> {
        Self::open_with(tag, true)
    }

    /// Like `open`, but without requiring `bwrap`, for tests that never reach the identity probe.
    fn open_with(tag: &str, need_bwrap: bool) -> Option<Self> {
        let id = crate::pack::next_tmp_id();
        let dir = session_fixture_root().join(format!("turbo_untrusted_cuts_{tag}_{id}"));
        fs::create_dir_all(dir.join("store")).unwrap();
        fs::create_dir_all(dir.join("proj")).unwrap();
        let toolchain_file = dir.join("proj/lean-toolchain");
        fs::write(toolchain_file, format!("{CUTS_TOOLCHAIN}\n")).unwrap();
        let store = TurboStore::open(Some(&dir.join("store"))).unwrap();
        let env = env_lock();
        let file = dir.join("proj/UntrustedSubgoalCuts.lean");
        let resolved = UntrustedCutEnv::resolve(&dir.join("proj"), &file);
        let no_lean = resolved.is_err();
        let UntrustedCutEnv {
            env_vars, lean_bin, ..
        } = resolved.unwrap_or_else(|_| UntrustedCutEnv {
            toolchain: String::new(),
            lean_path: String::new(),
            env_vars: HashMap::new(),
            lean_bin: PathBuf::new(),
        });
        let fx = Self {
            dir,
            store,
            env_vars,
            lean_bin,
            prefix: CUTS_PREFIX.to_string(),
            signature: CUTS_SIGNATURE.to_string(),
            name: "pair_double".to_string(),
        };
        let no_bwrap = need_bwrap
            && crate::module_builder::probe_bwrap_sandbox(&fx.dir.join("proj")).is_none();
        drop(env);
        if no_lean || no_bwrap {
            eprintln!("skipping {tag}: no Lean toolchain or no working bwrap");
            return None;
        }
        // Worker compilation is fixture setup, before any request deadline starts.
        crate::zygote::ensure_zygote_binary(&fx.store, &fx.lean_bin, &fx.env_vars).unwrap();
        Some(fx)
    }

    fn sandbox(&self) -> crate::zygote::UntrustedSandboxSpec {
        crate::zygote::UntrustedSandboxSpec {
            project_dir: self.dir.join("proj"),
        }
    }

    fn verify(&mut self, shards: &[(String, String)]) -> Result<UntrustedCutsVerdict> {
        let proj = self.dir.join("proj");
        verify_untrusted_subgoal_cuts(
            &mut self.store,
            &proj,
            &self.prefix,
            &self.signature,
            &self.name,
            shards,
        )
    }

    /// The receipt keys of a set: one per shard, then the discharge probe's when it can be built.
    /// The prefix imports nothing, so no module digest enters a key.
    fn receipt_keys(&self, shards: &[(String, String)]) -> Vec<String> {
        let labels: Vec<&str> = shards.iter().map(|(label, _)| label.as_str()).collect();
        let probe = cut_discharge_probe(&self.signature, &self.name, &labels).ok();
        let (prefix, name) = (&self.prefix, &self.name);
        let discharge = probe.map(|probe| {
            let (_, (_, key, _)) =
                cut_discharge_item(CUTS_TOOLCHAIN, &[], prefix, name, shards, probe);
            key
        });
        let key = |(label, source): &(String, String)| {
            untrusted_cut_store_key(CUTS_TOOLCHAIN, &[], prefix, label, source)
        };
        shards.iter().map(key).chain(discharge).collect()
    }
}

impl Drop for CutsFixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.dir);
    }
}

/// The set must be rejected, with `stage` first in the error chain; returns the whole chain.
fn assert_rejected_at(case: &str, result: Result<UntrustedCutsVerdict>, stage: &str) -> String {
    let error = format!("{:#}", result.expect_err("the set must be rejected"));
    let head = format!("Untrusted subgoal cuts rejected at the {stage} stage");
    assert!(error.starts_with(&head), "{case}: got {error}");
    error
}

#[test]
fn test_untrusted_subgoal_cuts_verifies_honest_chain() {
    let Some(mut fx) = CutsFixture::open("honest") else {
        return;
    };
    let _env = env_lock();
    let shards = honest_cuts();
    let verdict = fx.verify(&shards).unwrap();
    assert_eq!((verdict.shards_verified, verdict.hits), (3, 0));
    let hash = verdict.original_kernel_type_hash;
    assert!(!hash.is_empty());
    // A current receipt per shard, and one for the discharge probe.
    for key in fx.receipt_keys(&shards) {
        assert!(store_has_provenanced_subshard(&fx.store, &key), "{key}");
    }
    // The same set again replays no shard and attests the same statement.
    let again = fx.verify(&shards).unwrap();
    assert_eq!((again.shards_verified, again.hits), (3, 3));
    assert_eq!(again.original_kernel_type_hash, hash);
}

/// Without a working `bwrap` the replay fails closed: no worker starts outside a sandbox in its
/// place, and no receipt is minted.
#[test]
fn test_untrusted_cut_replay_fails_closed_without_bwrap() {
    let Some(mut fx) = CutsFixture::open_with("no_bwrap", false) else {
        return;
    };
    let _env = env_lock();
    let shards = honest_cuts();
    let key = fx.receipt_keys(&shards).swap_remove(0);
    let _bwrap_guard = crate::module_builder::BWRAP_TEST_ENV_LOCK
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let _none = crate::module_builder::ScopedTestBwrapOverride::set("__NONE__");
    let error = format!("{:#}", fx.replay(CUTS_PREFIX, &shards[..1]).unwrap_err());
    assert!(error.contains("requires a working bubblewrap"), "{error}");
    assert!(!fx.store.has_theorem_shard(&key));
}

#[test]
fn cut_gate_rejects_hash_commands_and_effects_before_replay() {
    for command in ["#eval 1", "#check True", "#compile c", "#print c", "run_cmd pure ()"] {
        let source = format!("theorem c : True := trivial\n{command}");
        gate_cut_shard("c", &source, "target").unwrap_err();
    }
    for proof in ["by run_tac pure ()", "by exact IO.println 1", "by liftIO (pure ())"] {
        gate_cut_shard("c", &format!("theorem c : True := {proof}"), "target").unwrap_err();
    }
    gate_cut_shard("c", "theorem c : True := trivial", "target").unwrap();
    assert!(untrusted_cut_store_key("tc", &[], "", "c", "").starts_with("untrusted-cuts-v5:"));
    // The derivation re-prepends the degraded marker (`key_carries_degrade`'s doc). The
    // tag is deliberately foreign (`FOREIGN_DEGRADE_TAG`): the mark must not depend on the
    // reason being known.
    assert!(untrusted_cut_store_key(
        "tc",
        &[format!(
            "{}:{FOREIGN_DEGRADE_TAG}:feed-1:call0",
            crate::lake_build::INVALID_SEARCH_DIRS_PREFIX
        )],
        "",
        "c",
        ""
    )
    .starts_with(crate::lake_build::INVALID_SEARCH_DIRS_PREFIX));
}

/// Reject effects before replay because the worker reports its verdict on stdout.
#[test]
fn test_untrusted_cut_gate_rejects_elaboration_time_effects() {
    for (_, source) in honest_cuts() {
        reject_cut_shard_effects("c", &source).unwrap();
    }
    let effects = [
        "by run_tac (IO.Process.run {cmd := \"id\"} *> pure ())",
        "by run_tac do let _ ← liftIO (IO.FS.readFile \"/etc/passwd\"); pure ()",
        "by\n  #eval IO.println 1\n  rfl",
        "by run_cmd pure ()\n  rfl",
        "(unsafe (unsafeCast ()))",
        "by exact (IO.getEnv \"HOME\" |> fun _ => rfl)",
        "by run_elab Lean.Elab.Term.evalTerm Nat (Lean.mkConst ``Nat) (← `(1)) *> pure ()",
        "@[implemented_by foo] rfl",
        "by exact (initialize ())",
    ];
    for proof in effects {
        let source = format!("theorem c (a b : Nat) : {EQ_A} := {proof}");
        let err = reject_cut_shard_effects("c", &source).unwrap_err();
        assert!(
            format!("{err:#}").contains("effects stage"),
            "{proof}: {err:#}"
        );
        let gated = gate_cut_shard("c", &source, "pair_double").unwrap_err();
        assert!(format!("{gated:#}").contains("rejected"), "{proof}");
    }
}

/// P1-3: the probe and the replays share one environment, resolved from the project alone. A
/// caller `LEAN_PATH` (another build of the imported modules) never enters it, every replay
/// resolves modules on exactly the probe's search path, and both run the pinned toolchain's `lean`.
#[test]
fn test_untrusted_cut_env_binds_probe_and_replays() {
    let fixture_root = session_fixture_root();
    let _env = env_lock();
    let id = crate::pack::next_tmp_id();
    let dir = fixture_root.join(format!("turbo_untrusted_cuts_env_{id}"));
    let proj = dir.join("proj");
    let shadow = dir.join("shadow");
    fs::create_dir_all(&proj).unwrap();
    fs::create_dir_all(&shadow).unwrap();
    fs::write(proj.join("lean-toolchain"), format!("{CUTS_TOOLCHAIN}\n")).unwrap();
    let file = proj.join("UntrustedSubgoalCuts.lean");
    let saved = std::env::var_os("LEAN_PATH");
    std::env::set_var("LEAN_PATH", &shadow);
    let resolved = UntrustedCutEnv::resolve(&proj, &file);
    let (probe, probe_lp, _) = crate::pr_verify::probe_lean_project_env(&proj, true).unwrap();
    match saved {
        Some(v) => std::env::set_var("LEAN_PATH", v),
        None => std::env::remove_var("LEAN_PATH"),
    }
    let Ok(env) = resolved else {
        eprintln!("skipping cut env binding: no {CUTS_TOOLCHAIN} toolchain");
        let _ = fs::remove_dir_all(&dir);
        return;
    };
    assert_eq!(env.toolchain, CUTS_TOOLCHAIN);
    assert_eq!(
        env.lean_path, probe_lp,
        "the replays search the probe's LEAN_PATH"
    );
    assert_eq!(env.env_vars.get("LEAN_PATH"), Some(&probe_lp));
    let shadow = shadow.to_string_lossy().to_string();
    assert!(
        !env.lean_path.split(':').any(|p| p == shadow),
        "{}",
        env.lean_path
    );
    assert_eq!(env.lean_bin, probe.lean_bin.canonicalize().unwrap());
    assert_eq!(
        env.env_vars.get("LEAN").map(PathBuf::from),
        Some(env.lean_bin.clone())
    );
    let _ = fs::remove_dir_all(&dir);
}

/// P1-3: a project whose Lake config sets Lean options for the file is rejected, since the probe
/// would elaborate the statement under them and the replays would not.
#[test]
fn test_untrusted_cut_env_rejects_project_lean_options() {
    let fixture_root = session_fixture_root();
    let _env = env_lock();
    let id = crate::pack::next_tmp_id();
    let dir = fixture_root.join(format!("turbo_untrusted_cuts_opts_{id}"));
    let proj = dir.join("proj");
    fs::create_dir_all(&proj).unwrap();
    fs::write(proj.join("lean-toolchain"), format!("{CUTS_TOOLCHAIN}\n")).unwrap();
    let lakefile = "name = \"cuts\"\ndefaultTargets = [\"Cuts\"]\n\n[leanOptions]\nautoImplicit = true\n\n[[lean_lib]]\nname = \"Cuts\"\nroots = [\"UntrustedSubgoalCuts\"]\n";
    fs::write(proj.join("lakefile.toml"), lakefile).unwrap();
    let file = proj.join("UntrustedSubgoalCuts.lean");
    let resolved = UntrustedCutEnv::resolve(&proj, &file);
    let _ = fs::remove_dir_all(&dir);
    let Err(err) = resolved else {
        panic!("a project with leanOptions must not resolve a replay environment");
    };
    let err = format!("{err:#}");
    if err.contains("toolchain") && !err.contains("Lean options") {
        eprintln!("skipping cut env options: {err}");
        return;
    }
    assert!(err.contains("Lean options"), "{err}");
}

const SORRY_PREMISE_PREFIX: &str = "theorem premise : False := sorry\n";

impl CutsFixture {
    /// The audited replay the shard and discharge stages run, over `env` with fresh keys.
    fn replay(&mut self, env: &str, shards: &[(String, String)]) -> Result<(usize, usize)> {
        let items: Vec<_> = shards
            .iter()
            .map(|(label, source)| {
                let key = untrusted_cut_store_key(CUTS_TOOLCHAIN, &[], env, label, source);
                (label.clone(), key, source.clone())
            })
            .collect();
        let sandbox = self.sandbox();
        replay_untrusted_cuts_audited(
            &mut self.store,
            CUTS_TOOLCHAIN,
            "",
            &self.env_vars,
            &self.lean_bin,
            &sandbox,
            env,
            &items,
            None,
        )
    }
}

fn premise_cut() -> Vec<(String, String)> {
    let source = "theorem cut : False := premise".to_string();
    vec![("cut".to_string(), source)]
}

/// P1-1: a cut that proves `False` from a `sorry` lemma in the prefix must not replay, though the
/// stubbed replay would admit the prefix `sorry` as a checkpoint.
#[test]
fn test_untrusted_cut_replay_rejects_sorry_reached_through_prefix() {
    let Some(mut fx) = CutsFixture::open("sorry_prefix_replay") else {
        return;
    };
    let _env = env_lock();
    let err = fx.replay(SORRY_PREMISE_PREFIX, &premise_cut()).unwrap_err();
    assert!(format!("{err:#}").contains("sorryAx"), "{err:#}");
    // The honest chain still replays under the strict audit.
    let honest = fx.replay(CUTS_PREFIX, &honest_cuts()[..1]).unwrap();
    assert_eq!(honest, (0, 1));
}

/// A replay whose item key carries the degrade marker VERIFIES but stores nothing: the
/// marker means the key was built over a DEGRADED import-hash list
/// (`untrusted_cut_store_key` re-prepends it), whose per-call belt entry no later run can
/// re-derive — the verified count moves while the store gains no row for the marked key.
/// The healthy-key control over the same fixture really stores, proven by the hit its
/// re-replay serves.
#[test]
fn test_untrusted_cut_replay_marked_key_stores_nothing() {
    let Some(mut fx) = CutsFixture::open("marked_key") else {
        return;
    };
    let _env = env_lock();
    let shards = honest_cuts();
    // The key production builds under a degrade: one import digest carries the marker
    // (`<prefix>:<reason>:<nonce>`), so the derived key carries it too. The shared
    // foreign tag proves the refusal is structural, never a tag-text match.
    let degraded_import = format!(
        "{}:{FOREIGN_DEGRADE_TAG}:fixture-nonce",
        crate::lake_build::INVALID_SEARCH_DIRS_PREFIX
    );
    let items: Vec<_> = shards[..1]
        .iter()
        .map(|(label, source)| {
            let key = untrusted_cut_store_key(
                CUTS_TOOLCHAIN,
                std::slice::from_ref(&degraded_import),
                CUTS_PREFIX,
                label,
                source,
            );
            assert!(
                key.contains(crate::lake_build::INVALID_SEARCH_DIRS_PREFIX),
                "fixture: a degraded import digest must mark the key: {key}"
            );
            (label.clone(), key, source.clone())
        })
        .collect();
    let sandbox = fx.sandbox();
    let replayed = replay_untrusted_cuts_audited(
        &mut fx.store,
        CUTS_TOOLCHAIN,
        "",
        &fx.env_vars,
        &fx.lean_bin,
        &sandbox,
        CUTS_PREFIX,
        &items,
        None,
    )
    .expect("an honest cut must replay under a marked key");
    assert_eq!(replayed, (0, 1), "verified, not hit");
    assert!(
        !fx.store.has_theorem_shard(&items[0].1),
        "a marked key must leave no row for the verified cut"
    );
    // The replay's own hit probe, read directly: a repeat replay of the marked items asks
    // exactly this, so it would verify again, without a second sandboxed replay.
    assert!(
        !store_has_provenanced_subshard(&fx.store, &items[0].1),
        "the replay's hit probe finds nothing under the marked key"
    );
    // Store-is-alive control through the same fixture, isolating the marker as the only
    // variable: the same cut keyed over a fresh, unmarked import digest (`fixture-nonce`)
    // verifies once and stores, so a repeat replay serves a HIT.
    // The skip above was the key's marker, not a dead store and not the other imports.
    let unmarked_import = "fixture-nonce".to_string();
    let control_items: Vec<_> = shards[..1]
        .iter()
        .map(|(label, source)| {
            let key = untrusted_cut_store_key(
                CUTS_TOOLCHAIN,
                std::slice::from_ref(&unmarked_import),
                CUTS_PREFIX,
                label,
                source,
            );
            (label.clone(), key, source.clone())
        })
        .collect();
    let replay_control = |fx: &mut CutsFixture| {
        let sandbox = fx.sandbox();
        replay_untrusted_cuts_audited(
            &mut fx.store,
            CUTS_TOOLCHAIN,
            "",
            &fx.env_vars,
            &fx.lean_bin,
            &sandbox,
            CUTS_PREFIX,
            &control_items,
            None,
        )
    };
    let stored = replay_control(&mut fx).expect("control replay");
    assert_eq!(stored, (0, 1), "the unmarked key's first replay verifies");
    assert!(
        fx.store.has_theorem_shard(&control_items[0].1),
        "control: the unmarked key stores the verified cut"
    );
    let hit = replay_control(&mut fx).expect("control re-replay");
    assert_eq!(hit, (1, 0), "control: the persisted row serves the re-replay as a hit");
    // The no-store verdict read straight from the tables: raw counts of the rows under the
    // marked key, with no lookup in between that could filter them, are zero, so the
    // lookup above found nothing because nothing was written, and it turns red only if
    // both write belts go (the replay's own key skip and the batch entrance's marked-key
    // filter). The replay's hit probe reads these same two tables by key with no key
    // filter, so a repeat replay of the marked items would verify again; no second
    // sandboxed replay is needed to show it. Control: the same counts over the key the
    // control replay stored under find its rows. That key is the control item's own: the
    // key hashes the import list it was built over (`fixture-nonce`), so a key rebuilt over
    // no imports names a row nobody wrote.
    let healthy_key = control_items[0].1.clone();
    let marked_key = &items[0].1;
    let rows_under = |key: &str| -> (i64, i64) {
        let count = |sql: &str| -> i64 {
            fx.store
                .conn
                .query_row(sql, rusqlite::params![key], |r| r.get(0))
                .expect("count rows by key")
        };
        (
            count("SELECT COUNT(*) FROM actions WHERE action_key = ?1"),
            count("SELECT COUNT(*) FROM action_outputs WHERE action_key = ?1"),
        )
    };
    let (healthy_actions, healthy_outputs) = rows_under(&healthy_key);
    assert!(
        healthy_actions == 1 && healthy_outputs >= 1,
        "control: the healthy key's action and output rows count ({healthy_actions}, {healthy_outputs})"
    );
    assert!(
        store_has_provenanced_subshard(&fx.store, &healthy_key),
        "control: the hit probe read above finds the healthy key's row"
    );
    assert_eq!(
        rows_under(marked_key),
        (0, 0),
        "no action or output row exists under the marked key"
    );
}

/// P1-1 end to end: `theorem target : False` is not verified by a cut over a `sorry` premise.
#[test]
fn test_untrusted_subgoal_cuts_rejects_false_from_sorry_premise() {
    let Some(mut fx) = CutsFixture::open("sorry_prefix") else {
        return;
    };
    let _env = env_lock();
    fx.prefix = SORRY_PREMISE_PREFIX.to_string();
    fx.signature = "theorem target : False".to_string();
    fx.name = "target".to_string();
    let err = fx.verify(&premise_cut()).unwrap_err();
    assert!(format!("{err:#}").contains("shard replay"), "{err:#}");
}

/// The discharge replay must elaborate the original statement to the attested kernel type hash on
/// its own reply, and only a receipt that records that hash is a hit.
#[test]
fn test_untrusted_subgoal_cuts_discharge_pins_the_attested_kernel_type() {
    use crate::zygote::{ZYGOTE_REPLAY_VERSION as R, ZYGOTE_SCANNER_VERSION as S};
    let Some(mut fx) = CutsFixture::open("discharge") else {
        return;
    };
    let _env = env_lock();
    let shards = honest_cuts();
    let key = fx.receipt_keys(&shards).pop().unwrap();
    let label = format!("{}__discharge", fx.name);
    // A receipt of the discharge from current versions that records no hash is a miss.
    let unpinned = serde_json::json!({"decl": label, "scanner_version": S, "replay_version": R});
    let bytes = serde_json::to_vec(&unpinned).unwrap();
    fx.store
        .put_theorem_shard(CUTS_TOOLCHAIN, &key, &label, &bytes, 1)
        .unwrap();
    assert!(store_has_provenanced_subshard(&fx.store, &key));
    let hash = fx.verify(&shards).unwrap().original_kernel_type_hash;
    let attests = |fx: &CutsFixture, hash: &str| {
        fx.store
            .has_attested_decl_receipt(&key, "trusted", &label, hash)
    };
    assert!(attests(&fx, &hash), "the replay records the attested hash");
    assert!(!attests(&fx, &"0".repeat(64)), "and no other");

    // Another hash for the same statement fails on the discharge's own reply.
    let labels: Vec<&str> = shards.iter().map(|(label, _)| label.as_str()).collect();
    let probe = cut_discharge_probe(&fx.signature, &fx.name, &labels).unwrap();
    let (chain, item) =
        cut_discharge_item(CUTS_TOOLCHAIN, &[], &fx.prefix, &fx.name, &shards, probe);
    let other = (format!("UntrustedCuts.{}", fx.name), "0".repeat(64));
    let sandbox = fx.sandbox();
    let replayed = replay_untrusted_cuts_audited(
        &mut fx.store,
        CUTS_TOOLCHAIN,
        "",
        &fx.env_vars,
        &fx.lean_bin,
        &sandbox,
        &chain,
        &[item],
        Some(&other),
    );
    let error = format!("{:#}", replayed.expect_err("the pinned replay must fail"));
    assert!(error.contains("kernel statement type mismatch"), "{error}");
}

/// The text gates, the size bounds and the probe's name checks each reject at their own stage,
/// all before the identity probe, so this needs no `bwrap`.
#[test]
fn test_untrusted_subgoal_cuts_gates_bounds_and_probe_names() {
    let Some(mut fx) = CutsFixture::open_with("gates", false) else {
        return;
    };
    let _env = env_lock();
    let stage_of = |fx: &mut CutsFixture, shards: &[(String, String)]| {
        let error = format!(
            "{:#}",
            fx.verify(shards).expect_err("the set must be rejected")
        );
        let head = "Untrusted subgoal cuts rejected at the ";
        let stage = error
            .strip_prefix(head)
            .and_then(|rest| rest.split(" stage").next());
        stage.unwrap_or(&error).to_string()
    };
    let theorem = |name: &str, rest: &str| format!("theorem {name} (a b : Nat) : {EQ_A} := {rest}");
    #[rustfmt::skip]
    let cases = [
        ("exit command", "cut_0", theorem("cut_0", "rfl\n#exit")),
        ("dotted label", "cut_0.evil", theorem("cut_0.evil", "rfl")),
        ("dotted name", "cut_0", theorem("cut_0.evil", "rfl")),
        ("where", "cut_0", theorem("cut_0", "aux where aux : doubleNat a = a + a := rfl")),
        ("let rec", "cut_0", theorem("cut_0", "by let rec aux : Nat -> Nat := fun n => n; rfl")),
    ];
    for (case, label, source) in cases {
        let mut shards = honest_cuts();
        shards[0] = (label.to_string(), source);
        assert_eq!(stage_of(&mut fx, &shards), "parse", "{case}");
    }

    // The bounds count shards and bytes. The text `x` is no theorem, so a set within them is
    // refused one stage later, by the parse gate.
    let shard = |i: usize, source: String| (format!("cut_{i}"), source);
    let many = |count: usize| (0..count).map(|i| shard(i, "x".into())).collect::<Vec<_>>();
    assert_eq!(stage_of(&mut fx, &many(257)), "size");
    assert_eq!(stage_of(&mut fx, &many(256)), "parse");
    let big = |len: usize| vec![shard(0, "x".repeat(len))];
    assert_eq!(stage_of(&mut fx, &big((1 << 20) + 1)), "size");
    assert_eq!(stage_of(&mut fx, &big(1 << 20)), "parse");

    // A binder, an instance binder included, named like a shard or a probe hypothesis has no probe;
    // names that only resemble them do.
    let honest = honest_cuts();
    let labels: Vec<&str> = honest.iter().map(|(label, _)| label.as_str()).collect();
    let tail = ": doubleNat a + doubleNat b = (a + b) + (a + b)";
    let signature = |binders: &str| format!("theorem pair_double (a b : Nat) {binders} {tail}");
    #[rustfmt::skip]
    let refused = ["(hcut0 : True)", "[cut_0 : Inhabited Nat]", "[hcut12 : Inhabited Nat]"];
    #[rustfmt::skip]
    let allowed = ["[inst : Inhabited Nat]", "[Inhabited Nat]", "(hcut : True)", "(hcutx : True)"];
    for binders in refused {
        fx.signature = signature(binders);
        assert_eq!(stage_of(&mut fx, &honest), "probe", "{binders}");
    }
    for binders in allowed {
        let probe = cut_discharge_probe(&signature(binders), "pair_double", &labels);
        assert!(probe.is_ok(), "{binders}");
    }
}

/// An imported module that changes under a byte-identical prefix must not serve a receipt.
#[test]
fn test_untrusted_subgoal_cuts_receipts_bind_imported_modules() {
    let Some(mut fx) = CutsFixture::open("imports") else {
        return;
    };
    let _env = env_lock();
    // `Imp` is a module of the project: its source sits under `proj`, the root the probe and the
    // replays resolve imports from, and `-R` names that root. The project's own search path, the
    // only one they use, starts at the library directory its `.olean` goes to.
    let proj = fx.dir.join("proj");
    let lib = proj.join(".lake/build/lib/lean");
    fs::create_dir_all(&lib).unwrap();
    let compile = |fx: &CutsFixture, value: u8| {
        let source = proj.join("Imp.lean");
        fs::write(&source, format!("def impN : Nat := {value}\n")).unwrap();
        let built = Command::new(&fx.lean_bin)
            .envs(&fx.env_vars)
            .arg(&source)
            .arg("-R")
            .arg(&proj)
            .arg("-o")
            .arg(lib.join("Imp.olean"))
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&built.stderr);
        assert!(built.status.success(), "compiling Imp: {stderr}");
    };
    // The import digest a verify binds into its receipt keys, resolved the way a verify does.
    let imports = |fx: &CutsFixture| {
        let file = proj.join("UntrustedSubgoalCuts.lean");
        let env = UntrustedCutEnv::resolve(&proj, &file).unwrap();
        compute_imported_olean_interface_hashes(&fx.prefix, &proj, Some(env.lean_path.as_str()))
    };
    fx.prefix = format!("import Imp\n{CUTS_PREFIX}");
    let shards = honest_cuts();
    let hits = |fx: &mut CutsFixture| fx.verify(&shards).unwrap().hits;
    compile(&fx, 2);
    assert_eq!(hits(&mut fx), 0, "nothing to reuse yet");
    // The receipts the first verify stored are keyed on a non-empty digest of `Imp`, so the
    // recompile below is what moves their keys.
    let digest = imports(&fx);
    assert!(
        !digest.is_empty(),
        "no import digest enters the receipt keys"
    );
    for (label, source) in &shards {
        let key = untrusted_cut_store_key(CUTS_TOOLCHAIN, &digest, &fx.prefix, label, source);
        assert!(
            store_has_provenanced_subshard(&fx.store, &key),
            "{label}: {digest:?}"
        );
    }
    assert_eq!(hits(&mut fx), 3, "the same module serves every receipt");
    compile(&fx, 3);
    assert_eq!(hits(&mut fx), 0, "a changed module serves no receipt");
}

#[test]
fn test_untrusted_subgoal_cuts_rejects_adversarial_sets_at_the_pinned_stage() {
    let Some(mut fx) = CutsFixture::open("adversarial") else {
        return;
    };
    let _env = env_lock();
    let both = hyp(EQ_A, 0) + &hyp(EQ_B, 1);
    let tail = |command: &str| ("cut_0".into(), format!("{}\n{command}", honest_cuts()[0].1));
    let mutant = |name, stage, i, shard| (name, stage, with_shard(i, shard));
    #[rustfmt::skip]
    let cases = [
        // Every shard replays over the prefix alone, so an earlier one cannot name a later one.
        mutant("forward name", "shard replay", 0, cut("cut_0", "", EQ_A, "by have _ := cut_1; rfl")),
        // These replay shard by shard; only the original statement is out of reach of the chain.
        mutant("outer signature swap", "discharge", 2, cut("concl", &both, "a = a", "rfl")),
        mutant("forward hypothesis", "discharge", 0, cut("cut_0", &hyp(EQ_B, 1), EQ_A, "rfl")),
        // A shard named `Nat` changes what the original statement means beside the shards.
        mutant("shadowing shard", "identity pin", 0, cut("Nat", "", EQ_A, "rfl")),
        // The text gates run before anything is replayed.
        mutant("sorry", "hygiene", 1, cut("cut_1", &hyp(EQ_A, 0), EQ_B, "by sorry")),
        mutant("other name", "parse", 0, ("cut_0".into(), cut("other", "", EQ_A, "rfl").1)),
        mutant("second theorem", "parse", 0, tail("theorem evil : True := trivial")),
        mutant("scope command", "parse", 0, tail("open Nat")),
        mutant("exit command", "parse", 0, tail("#exit")),
        mutant("original name", "parse", 0, cut("pair_double", "", EQ_A, "rfl")),
        mutant("label is a binder", "probe", 0, cut("a", "", EQ_A, "rfl")),
    ];
    for (case, stage, shards) in cases {
        let stored = |fx: &CutsFixture| -> Vec<bool> {
            let has = |key: &String| fx.store.has_theorem_shard(key);
            fx.receipt_keys(&shards).iter().map(has).collect()
        };
        let before = stored(&fx);
        assert_rejected_at(case, fx.verify(&shards), stage);
        let after = stored(&fx);
        match stage {
            // The gates and the probe come before any replay: nothing is written.
            "hygiene" | "parse" | "probe" => assert_eq!(before, after, "{case}"),
            // This case runs first, on an empty store: the failing shard stops the replay.
            "shard replay" => assert!(!after.contains(&true), "{case}"),
            // The shards replayed, and the discharge probe did not.
            _ => assert_eq!(after.last(), Some(&false), "{case}"),
        }
    }

    // A signature with an anonymous binder has no argument list to apply; one that does not
    // elaborate cannot be attested.
    let honest = honest_cuts();
    fx.signature = "theorem pair_double (_ : Nat) : True".to_string();
    assert_rejected_at("anonymous binder", fx.verify(&honest), "probe");
    fx.signature = "theorem pair_double (a b : Nat) : a = \"x\"".to_string();
    assert_rejected_at("unattestable", fx.verify(&honest), "identity");

    // The same shadowing where the statement still elaborates but means something else: the
    // auto-bound `n` becomes the shard `n`. The set discharges, so only the kernel hash refuses it.
    let pin = |label: &str, source: &str| (label.to_string(), source.to_string());
    let concl = pin("concl", "theorem concl (h0 : True) : n = n := rfl");
    let n_cut = pin("n_cut", "theorem n_cut : True := trivial");
    let n = pin("n", "theorem n : True := trivial");
    let (beside, rebound) = (vec![n_cut, concl.clone()], vec![n, concl]);
    fx.prefix = "namespace Pin\n".to_string();
    fx.signature = "theorem pin_orig : n = n".to_string();
    fx.name = "pin_orig".to_string();
    assert_eq!(fx.verify(&beside).unwrap().shards_verified, 2);
    let probe = cut_discharge_probe(&fx.signature, &fx.name, &["n", "concl"]).unwrap();
    let (chain, item) =
        cut_discharge_item(CUTS_TOOLCHAIN, &[], &fx.prefix, &fx.name, &rebound, probe);
    let sandbox = fx.sandbox();
    let replayed = replay_untrusted_cuts_audited(
        &mut fx.store,
        CUTS_TOOLCHAIN,
        "",
        &fx.env_vars,
        &fx.lean_bin,
        &sandbox,
        &chain,
        &[item],
        None,
    );
    assert_eq!(replayed.unwrap(), (0, 1));
    let error = assert_rejected_at("rebound name", fx.verify(&rebound), "identity pin");
    assert!(error.contains("kernel statement type mismatch"), "{error}");
}

#[test]
fn test_untrusted_subgoal_cuts_receipt_provenance() {
    use crate::zygote::{ZYGOTE_REPLAY_VERSION as R, ZYGOTE_SCANNER_VERSION as S};
    let Some(mut fx) = CutsFixture::open("provenance") else {
        return;
    };
    let _env = env_lock();
    let shards = honest_cuts();
    let keys = fx.receipt_keys(&shards);
    // Receipts under the derived keys: current for the first shard, from an older scanner for the
    // second and from an older replay for the third. The two stale ones are misses.
    for (key, (scanner, replay)) in keys.iter().zip([(S, R), (S - 1, R), (S, R - 1)]) {
        let seed = serde_json::json!({"scanner_version": scanner, "replay_version": replay});
        let receipt = serde_json::to_vec(&seed).unwrap();
        fx.store
            .put_theorem_shard(CUTS_TOOLCHAIN, key, "seed", &receipt, 1)
            .unwrap();
    }
    let current = |fx: &CutsFixture| -> Vec<bool> {
        let current = |key: &String| store_has_provenanced_subshard(&fx.store, key);
        keys.iter().map(current).collect()
    };
    assert_eq!(current(&fx), [true, false, false, false]);
    // The stale receipts are replayed and replaced; the current one is a hit.
    let verdict = fx.verify(&shards).unwrap();
    assert_eq!((verdict.shards_verified, verdict.hits), (3, 1));
    assert_eq!(current(&fx), [true; 4]);
}

#[test]
fn test_closed_loop_fission_plan_incremental_edit_skips_unchanged_have_cuts() {
    let tmp_dir = session_fixture_root().join(format!(
        "turbo_closed_loop_fission_test_{}",
        crate::pack::next_tmp_id()
    ));
    let _ = fs::remove_dir_all(&tmp_dir);
    let (store_dir, proj_dir) = (tmp_dir.join("store"), tmp_dir.join("proj"));
    fs::create_dir_all(&store_dir).unwrap();
    fs::create_dir_all(&proj_dir).unwrap();

    let toolchain = "leanprover/lean4:v4.36.0";
    fs::write(proj_dir.join("lean-toolchain"), format!("{}\n", toolchain)).unwrap();
    let mut store = TurboStore::open(Some(&store_dir)).unwrap();
    let (env_vars, lean_bin) =
        crate::pack::resolve_server_lean_env_and_bin(&store, toolchain, "").unwrap();
    if !lean_bin.exists() && Command::new(&lean_bin).arg("--version").output().is_err() {
        let _ = fs::remove_dir_all(&tmp_dir);
        return;
    }
    // Worker compilation is fixture setup, before any request deadline starts.
    crate::zygote::ensure_zygote_binary(&store, &lean_bin, &env_vars).unwrap();

    let lean_file = proj_dir.join("FissionLoopTest.lean");
    let canon_proj = proj_dir.canonicalize().unwrap_or_else(|_| proj_dir.clone());
    let src_v1 = "def stepA (n : Nat) : Nat := n + 1\ndef stepB (n : Nat) : Nat := n + 2\ntheorem multi_step_thm (a b : Nat) : (a + 1) + (b + 2) = a + b + 3 := by\n  have h1 : a + 1 = 1 + a := by\n    omega\n  have h2 : b + 2 = 2 + b := by\n    omega\n  have h3 : (1 + a) + (2 + b) = a + b + 3 := by\n    omega\n  omega\n";
    fs::write(&lean_file, src_v1).unwrap();
    let canon_file = lean_file
        .canonicalize()
        .unwrap_or_else(|_| lean_file.clone());

    let test_kp = crate::kernel::resolve_kernel_engine(
        crate::kernel::KernelEngineSelection::Standard,
        toolchain,
    )
    .unwrap();
    let run_decl = |st: &mut TurboStore, src: &str| {
        fs::write(&lean_file, src).unwrap();
        let mut split = split_lean_source(src, &[]);
        let mut cb3 = None;
        let t0 = Instant::now();
        let res = check_single_decl(
            st,
            true,
            false,
            false,
            &test_kp,
            &t0,
            &lean_file,
            &lean_file,
            &canon_file,
            &canon_proj,
            toolchain,
            "multi_step_thm",
            src.to_string(),
            &mut cb3,
            &mut split,
            true,
            0,
            None,
            false,
        );
        (res, split)
    };

    let (res_v1, split_v1) = run_decl(&mut store, src_v1);
    assert_eq!(res_v1.unwrap()["status"], "theorem_verified");
    let shard_v1 = &split_v1.shards[0];
    let subs_v1 = splitter::fission_theorem_have_blocks(
        &extract_decl_source_from_file(src_v1, shard_v1),
        "multi_step_thm",
    );
    assert_eq!(subs_v1.len(), 4);
    for sub in &subs_v1 {
        assert!(store.has_theorem_shard(&compute_fission_store_key(
            toolchain,
            &shard_v1.prefix_env_hash,
            &sub.sub_shard_key
        )));
    }

    let src_v2 = src_v1.replacen(
        "    omega\n  omega\n",
        "    omega\n  rw [h1, h2]\n  exact h3\n",
        1,
    );
    let (res_v2, _) = run_decl(&mut store, &src_v2);
    let res_v2 = res_v2.unwrap();
    assert_eq!(
        (
            res_v2["status"].as_str(),
            res_v2["fission_cached_subshards"].as_i64(),
            res_v2["fission_verified_subshards"].as_i64(),
            res_v2["winning_accelerator"].as_str()
        ),
        (
            Some("theorem_verified"),
            Some(3),
            Some(1),
            Some("builtin:cut-fission")
        )
    );

    let src_v3 = src_v1.replacen(
        "    omega\n  omega\n",
        "    omega\n  exact nonexistent_lemma_xyz\n",
        1,
    );
    assert!(run_decl(&mut store, &src_v3).0.is_err());
    let _ = fs::remove_dir_all(&tmp_dir);
}

#[test]
fn test_batch_fission_ipc_verifies_multiple_have_cuts_in_single_roundtrip() {
    let tmp_dir = session_fixture_root().join(format!(
        "turbo_batch_fission_ipc_test_{}",
        crate::pack::next_tmp_id()
    ));
    let _ = fs::remove_dir_all(&tmp_dir);
    fs::create_dir_all(&tmp_dir).unwrap();
    let store = TurboStore::open(Some(&tmp_dir)).unwrap();
    let toolchain = "leanprover/lean4:v4.36.0";
    let (env_vars, lean_bin) =
        crate::pack::resolve_server_lean_env_and_bin(&store, toolchain, "").unwrap();
    if !lean_bin.exists() && Command::new(&lean_bin).arg("--version").output().is_err() {
        let _ = fs::remove_dir_all(&tmp_dir);
        return;
    }
    // Worker compilation is fixture setup, before any request deadline starts.
    crate::zygote::ensure_zygote_binary(&store, &lean_bin, &env_vars).unwrap();

    let prefix_src = "def incNat (n : Nat) : Nat := n + 1\n";
    let thm_decl = "theorem batch_cut_thm (a b : Nat) : incNat a + incNat b = a + b + 2 := by\n  have h1 : incNat a = a + 1 := by\n    rfl\n  have h2 : incNat b = b + 1 := by\n    rfl\n  omega\n";
    let sub_decl_sources: Vec<String> =
        splitter::fission_theorem_have_blocks(thm_decl, "batch_cut_thm")
            .into_iter()
            .map(|s| s.sub_decl_source)
            .collect();
    assert_eq!(sub_decl_sources.len(), 3);

    let reply = crate::zygote::eval_subshards_batch_via_zygote(
        &store,
        toolchain,
        "",
        &env_vars,
        &lean_bin,
        prefix_src,
        &sub_decl_sources,
        &[],
    )
    .unwrap();
    assert!(reply.import_ok && reply.ok && reply.subshards_verified == 3);

    let mut bad_sub_decl_sources = sub_decl_sources;
    bad_sub_decl_sources[1] =
        "theorem _fission_cut_1 (a b : Nat) : incNat b = b + 999 := sorry\n".to_string();
    let bad_reply = crate::zygote::eval_subshards_batch_via_zygote(
        &store,
        toolchain,
        "",
        &env_vars,
        &lean_bin,
        prefix_src,
        &bad_sub_decl_sources,
        &[],
    )
    .unwrap();
    assert!(!bad_reply.ok && bad_reply.subshards_verified == 1);
    let _ = fs::remove_dir_all(&tmp_dir);
}

#[test]
fn test_race_candidates_single_roundtrip_speculative_tactic_replay() {
    let tmp_dir = session_fixture_root().join(format!(
        "turbo_race_candidates_test_{}",
        crate::pack::next_tmp_id()
    ));
    let _ = fs::remove_dir_all(&tmp_dir);
    fs::create_dir_all(&tmp_dir).unwrap();
    let store = TurboStore::open(Some(&tmp_dir)).unwrap();
    let toolchain = "leanprover/lean4:v4.36.0";
    let (env_vars, lean_bin) =
        crate::pack::resolve_server_lean_env_and_bin(&store, toolchain, "").unwrap();
    if !lean_bin.exists() && Command::new(&lean_bin).arg("--version").output().is_err() {
        let _ = fs::remove_dir_all(&tmp_dir);
        return;
    }
    // Worker compilation is fixture setup, before any request deadline starts.
    crate::zygote::ensure_zygote_binary(&store, &lean_bin, &env_vars).unwrap();

    let candidates: Vec<String> = [
        "theorem race_thm (a b : Nat) : a + b = b + a := rfl\n",
        "theorem race_thm (a b : Nat) : a + b = b + a := sorry\n",
        "theorem race_thm (a b : Nat) : a + b = b + a := by omega\n",
        "theorem race_thm (a b : Nat) : a + b = b + a := by simp [Nat.add_comm]\n",
    ]
    .into_iter()
    .map(String::from)
    .collect();

    let reply = crate::zygote::eval_candidates_race_via_zygote(
        &store,
        toolchain,
        "",
        &env_vars,
        &lean_bin,
        "def stepAdd (n : Nat) : Nat := n + 1\n",
        &candidates,
        &[],
    )
    .unwrap();
    assert!(reply.import_ok && reply.ok && matches!(reply.winning_candidate_idx, Some(2 | 3)));
    let _ = fs::remove_dir_all(&tmp_dir);
}

#[test]
fn test_law15_c_abi_routing_and_prng_exports() {
    use crate::c_abi::*;

    unsafe {
        assert_eq!(turbo_spec_node_effective_cost(0, 0, 420, 1), 420);
        assert_eq!(
            turbo_spec_node_effective_cost(1500, 3, 400, 2),
            1500 + (4 * 400) / 2
        );
        assert_eq!(turbo_spec_is_remote_eligible(0, 1, 1), 0);
        assert_eq!(turbo_spec_is_remote_eligible(2, 0, 1), 0);
        assert_eq!(turbo_spec_is_remote_eligible(2, 1, 1), 1);
        assert_eq!(turbo_spec_should_switch_route(420, 1800, 1), 0);
        assert_eq!(turbo_spec_should_switch_route(1800, 900, 1), 1);
        assert_eq!(turbo_spec_should_switch_route(1800, 900, 0), 0);
        assert_eq!(turbo_spec_classify_compute_target(1024, 1, 1, 1, 1), 0);
        assert_eq!(turbo_spec_classify_compute_target(65536, 0, 1, 1, 1), 2);
        assert_eq!(turbo_spec_classify_compute_target(65536, 1, 0, 1, 1), 1);
        assert_ne!(turbo_spec_splitmix64(1), turbo_spec_splitmix64(2));
        assert_eq!(turbo_spec_boundary_u256_limb(2, 0), u64::MAX);
        assert_eq!(turbo_spec_gen_u256_limb(2, 42, 0, 0), u64::MAX);
        assert_eq!(turbo_spec_u256_lt(1, 0, 0, 0, 2, 0, 0, 0), 1);
        assert_eq!(turbo_spec_u256_lt(5, 0, 0, 1, 9, 0, 0, 0), 0);
        assert_eq!(turbo_spec_eval_u64_binop(0, 10, 20), 30);
        assert_eq!(turbo_spec_eval_u64_binop(1, 5, 20), 0);
        assert_eq!(turbo_spec_step_verdict_consistent(1, 1), 1);
        assert_eq!(turbo_spec_step_verdict_consistent(1, 0), 0);
    }
}

#[test]
fn test_stage1_qualified_decl_selection_cli_and_stateful() {
    // Unit-test executables live in <profile>/deps; exercise the actual CLI too.
    let mut build = Command::new(env!("CARGO"));
    build
        .arg("build")
        .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."));
    if !cfg!(debug_assertions) {
        build.arg("--release");
    }
    assert!(build.status().unwrap().success());
    let binary = std::env::current_exe()
        .unwrap()
        .ancestors()
        .skip(1)
        .find_map(|d| {
            let p = d.join("turbo-lean");
            p.is_file().then_some(p)
        })
        .unwrap();
    let dir = session_fixture_root().join(format!(
        "turbo_stage1_selection_{}",
        crate::pack::next_tmp_id()
    ));
    fs::create_dir_all(&dir).unwrap();
    fs::write(dir.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
    let file = dir.join("Selection.lean");
    let good = "namespace A\ntheorem same (n : Nat) : n = n := rfl\nend A\n";
    let bad = "namespace B\ntheorem same (n : Nat) : n = n + 1 := by rfl\nend B\n";
    let indented = format!("{good}{bad}")
        .lines()
        .map(|line| format!("  {line}\n"))
        .collect::<String>();
    let quoted = format!("def message := \"\nnamespace Literal\ntheorem same (n : Nat) : n = n + 1 := by rfl\nend Literal\n\"\n{good}{bad}");
    for (order, src) in [
            format!("{good}{bad}"),
            format!("{bad}{good}"),
            indented,
            quoted,
            "namespace B\ndef message : String := \"\nend B\nnamespace A\n\"\ntheorem same (n : Nat) : n = n + 1 := by rfl\nend B\n".to_string() + good,
        ]
        .iter()
        .enumerate()
        {
            fs::write(&file, src).unwrap();
            let cache = dir.join(format!("cache{order}"));
            let mut store = TurboStore::open(Some(&dir.join(format!("stateful{order}")))).unwrap();
            for target in ["A.same", "same", "B.same", "Other.A.same", "Literal.same"] {
                let stateful = crate::fast_check::evaluate_agent_step_value(
                    &mut store,
                    &file,
                    Some(target),
                    Some(&dir),
                    false,
                    false,
                );
                match target {
                    "same" => assert!(stateful
                        .unwrap_err()
                        .to_string()
                        .contains("Ambiguous declaration")),
                    "Other.A.same" | "Literal.same" => assert!(stateful.is_err()),
                    _ => {
                        let value = stateful.unwrap();
                        assert_eq!(value["decl"], target);
                        assert_eq!(
                            value["status"],
                            if target == "A.same" {
                                "theorem_verified"
                            } else {
                                "counterexample_rejected"
                            }
                        );
                    }
                }
                for command in ["agent-step", "fast-check"] {
                    let mut cli = Command::new(&binary);
                    cli.current_dir(&dir)
                        .arg("--cache-dir")
                        .arg(&cache)
                        .args(["--json", command])
                        .arg(&file)
                        .args(["--decl", target]);
                    if command == "agent-step" {
                        cli.arg("--project-dir").arg(&dir);
                    }
                    let output = cli.output().unwrap();
                    let stderr = String::from_utf8_lossy(&output.stderr);
                    let stdout = String::from_utf8_lossy(&output.stdout);
                    if matches!(target, "same" | "Other.A.same" | "Literal.same") {
                        assert!(
                            !output.status.success(),
                            "{command} {target}: {stdout} {stderr}"
                        );
                        if target == "same" {
                            assert!(
                                stderr.contains("Ambiguous declaration")
                                    && stderr.contains("A.same")
                                    && stderr.contains("B.same"),
                                "{stderr}"
                            );
                        }
                        assert!(!stdout.contains("counterexample"), "{stdout}");
                        continue;
                    }
                    let value: serde_json::Value = serde_json::from_slice(&output.stdout)
                        .unwrap_or_else(|_| panic!("{command} {target}: {stdout} {stderr}"));
                    if command == "agent-step" {
                        assert!(output.status.success(), "{stderr}");
                        assert_eq!(value["decl"], target);
                        assert_eq!(
                            value["status"],
                            if target == "A.same" {
                                "theorem_verified"
                            } else {
                                "counterexample_rejected"
                            }
                        );
                    } else {
                        assert_eq!(value["decl_name"], target);
                        assert_eq!(value["verified"], target == "A.same");
                        assert_eq!(
                            value["status"],
                            if target == "A.same" {
                                "ok"
                            } else {
                                "counterexample_found"
                            }
                        );
                    }
                }
            }
        }
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn test_check_qualified_decl_rebuilds_legacy_stat_split() {
    let dir = session_fixture_root().join(format!(
        "turbo_legacy_qualified_split_{}",
        crate::pack::next_tmp_id()
    ));
    let proj = dir.join("proj");
    fs::create_dir_all(&proj).unwrap();
    fs::write(proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
    let file = proj.join("Legacy.lean");
    // Checking A must succeed even though the later, same-spelled B theorem is invalid.
    let src = "namespace A\ntheorem same : True := True.intro\nend A\nnamespace B\ntheorem same : False := True.intro\nend B\n";
    fs::write(&file, src).unwrap();
    let mut store = TurboStore::open(Some(&dir.join("store"))).unwrap();
    let src_b3 = blake3::hash(src.as_bytes()).to_hex().to_string();
    let split = split_lean_source(src, &[]);
    let mut legacy = serde_json::to_value(ShmCachedFileSplit {
        src_blake3: src_b3.clone(),
        split_key: format!("file-split:v3:{}", src_b3),
        split: compact_split_for_shm_cache(&split),
        prefix_src: String::new(),
        known_modified: false,
        dep_hashes: Vec::new(),
    })
    .unwrap();
    for shard in legacy["split"]["shards"].as_array_mut().unwrap() {
        shard["name"] = serde_json::json!("same");
        shard.as_object_mut().unwrap().remove("qualified_name");
    }
    let canon_file = file.canonicalize().unwrap();
    let (ms, mn, sz) = TurboStore::extract_file_stat_tuple(&fs::metadata(&file).unwrap());
    let pk = canon_file.to_string_lossy();
    let hash_for_version = |version: &[u8]| {
        let mut hash = blake3::Hasher::new();
        hash.update(version);
        hash.update(pk.as_bytes());
        hash.update(b":");
        hash.update(&ms.to_le_bytes());
        hash.update(&mn.to_le_bytes());
        hash.update(&sz.to_le_bytes());
        hash.finalize().to_hex().to_string()
    };
    let old_hash = hash_for_version(b"single-stat-split:v3\n");
    let splits_dir = shm_file_splits_dir(&store);
    let old_path = splits_dir.join(format!("st_{}.json", &old_hash[..24]));
    fs::write(&old_path, serde_json::to_vec(&legacy).unwrap()).unwrap();
    // The previous PR head stored nonempty, but lexically wrong, identities.
    let stale_hash = hash_for_version(b"single-stat-split:v6\n");
    let stale_path = splits_dir.join(format!("st_{}.json", &stale_hash[..24]));
    for shard in legacy["split"]["shards"].as_array_mut().unwrap() {
        shard["qualified_name"] = serde_json::json!("Wrong.same");
    }
    fs::write(&stale_path, serde_json::to_vec(&legacy).unwrap()).unwrap();

    let new_hash = compute_single_stat_hash(&pk, ms, mn, sz);
    assert_ne!(new_hash, old_hash);
    assert_ne!(new_hash, stale_hash);

    let result = evaluate_check_command_value(
        &mut store,
        file.clone(),
        Some("A.same".into()),
        proj.clone(),
    )
    .unwrap();
    assert_eq!(result["status"], "theorem_verified");
    assert_eq!(result["decl"], "A.same");
    let rebuilt: ShmCachedFileSplit = serde_json::from_slice(
        &fs::read(splits_dir.join(format!("st_{}.json", &new_hash[..24]))).unwrap(),
    )
    .unwrap();
    assert_eq!(rebuilt.split.shards[0].decl_name(), "A.same");
    assert_eq!(rebuilt.split.shards[1].decl_name(), "B.same");
    let warm = evaluate_check_command_value(
        &mut store,
        file.clone(),
        Some("A.same".into()),
        proj.clone(),
    )
    .unwrap();
    assert_eq!(warm["status"], "theorem_cache_hit");
    let agent = crate::fast_check::evaluate_agent_step_value(
        &mut store,
        &file,
        Some("A.same"),
        Some(&proj),
        false,
        false,
    )
    .unwrap();
    assert_eq!(agent["status"], "theorem_cache_hit");
    assert_eq!(agent["shard_hits"], 1);
    let ambiguous = crate::fast_check::evaluate_agent_step_value(
        &mut store,
        &file,
        Some("same"),
        Some(&proj),
        false,
        false,
    )
    .unwrap_err();
    assert!(ambiguous.to_string().contains("Ambiguous declaration"));
    assert!(evaluate_check_command_value(&mut store, file, Some("B.same".into()), proj).is_err());
    let _ = fs::remove_file(old_path);
    let _ = fs::remove_file(stale_path);
    let _ = fs::remove_file(splits_dir.join(format!("st_{}.json", &new_hash[..24])));
    let _ = fs::remove_dir_all(dir);
}

#[test]
fn test_check_decl_stat_cache_reconstructs_signature_and_proof_telemetry() {
    let tmp_dir = session_fixture_root().join(format!(
        "turbo_stat_cache_telemetry_{}",
        crate::pack::next_tmp_id()
    ));
    let _ = fs::remove_dir_all(&tmp_dir);
    let (store_dir, proj_dir) = (tmp_dir.join("store"), tmp_dir.join("proj"));
    fs::create_dir_all(&store_dir).unwrap();
    fs::create_dir_all(&proj_dir).unwrap();

    let toolchain = "leanprover/lean4:v4.36.0";
    fs::write(proj_dir.join("lean-toolchain"), format!("{}\n", toolchain)).unwrap();
    let lean_file = proj_dir.join("StatCacheTelemetry.lean");
    let src = "theorem stat_cache_eq_thm (a b : Nat) (h : a = b) : Nat.succ a = Nat.succ b := by\n  simp only [h]\n";
    fs::write(&lean_file, src).unwrap();

    let mut store = TurboStore::open(Some(&store_dir)).unwrap();
    let split = split_lean_source(src, &[]);
    let shard = &split.shards[0];
    let attested = confirm_decl_identity(src, shard, &proj_dir, &lean_file).unwrap();
    let shard_key = compute_shard_key(toolchain, shard);
    let receipt = make_attested_shard_receipt_bytes(
        &shard.name,
        &shard.prefix_env_hash,
        &shard.stmt_hash,
        &shard.proof_hash,
        db::now_unix(),
        Some(&attested.kernel_type_hash),
    )
    .unwrap();
    store
        .batch_publish_theorem_shards(
            toolchain,
            "trusted",
            &[(shard_key, shard.name.clone(), receipt, 1)],
        )
        .unwrap();

    let first = evaluate_check_command_value(
        &mut store,
        lean_file.clone(),
        Some("stat_cache_eq_thm".to_string()),
        proj_dir.clone(),
    )
    .unwrap();
    let second = evaluate_check_command_value(
        &mut store,
        lean_file.clone(),
        Some("stat_cache_eq_thm".to_string()),
        proj_dir.clone(),
    )
    .unwrap();

    for res in [&first, &second] {
        assert_eq!(res["status"], "theorem_cache_hit");
        assert_eq!(res["goal_head"], "Eq");
        assert_eq!(res["tactic_skeleton"], "simp_only");
        assert!(res["stmt_nodes"].as_u64().unwrap_or(0) > 4);
        assert!(res["proof_term_nodes"].as_u64().unwrap_or(0) > 0);
        let consts: Vec<&str> = res["stmt_consts"]
            .as_array()
            .unwrap()
            .iter()
            .filter_map(|v| v.as_str())
            .collect();
        assert!(consts.contains(&"Nat") && consts.contains(&"Nat.succ"));
    }
    assert_eq!(first["stmt_nodes"], second["stmt_nodes"]);
    assert_eq!(first["stmt_depth"], second["stmt_depth"]);
    assert_eq!(first["num_binders"], second["num_binders"]);
    assert_eq!(first["stmt_consts"], second["stmt_consts"]);
    let _ = fs::remove_dir_all(&tmp_dir);
}

#[test]
fn test_fission_store_key_namespaces_axiom_allowlist_and_mcp_rechecks_dependents() {
    let fixture_root = session_fixture_root();
    let _bwrap_guard = crate::module_builder::BWRAP_TEST_ENV_LOCK
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let prev_allow = std::env::var(splitter::ALLOWED_AXIOMS_ENV).ok();
    std::env::remove_var(splitter::ALLOWED_AXIOMS_ENV);
    let k_default = compute_fission_store_key("tc", "pref", "sub0");
    std::env::set_var(splitter::ALLOWED_AXIOMS_ENV, "*");
    let k_wildcard = compute_fission_store_key("tc", "pref", "sub0");
    std::env::set_var(splitter::ALLOWED_AXIOMS_ENV, "*._native.bv_decide.ax_*");
    let k_bv = compute_fission_store_key("tc", "pref", "sub0");
    match prev_allow {
        Some(v) => std::env::set_var(splitter::ALLOWED_AXIOMS_ENV, v),
        None => std::env::remove_var(splitter::ALLOWED_AXIOMS_ENV),
    }
    assert_ne!(k_default, k_wildcard);
    assert_ne!(k_default, k_bv);
    assert_ne!(k_wildcard, k_bv);

    let dir = fixture_root.join(format!(
        "turbo_mcp_nonlocal_recheck_{}_{}",
        std::process::id(),
        crate::pack::next_tmp_id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(dir.join("P")).unwrap();
    fs::write(dir.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
    fs::write(
            dir.join("lakefile.toml"),
            "name = \"p\"\n[[lean_lib]]\nname = \"P\"\nglobs = [\"P.+\"]\n[[lean_exe]]\nname = \"app\"\nroot = \"Main\"\n",
        )
        .unwrap();
    let a_src = "theorem t (n : Nat) : n + 0 = n := by\n  simp\n";
    fs::write(dir.join("P/A.lean"), a_src).unwrap();
    fs::write(
        dir.join("P/B.lean"),
        "import P.A\ntheorem u (m : Nat) : m + 0 = m := by\n  omega\n",
    )
    .unwrap();
    fs::write(
        dir.join("Main.lean"),
        "import P.A\ntheorem exe_dep (m : Nat) : m + 0 = m := t m\ndef main : IO Unit := pure ()\n",
    )
    .unwrap();
    let ok = |c: &mut Command| c.current_dir(&dir).output().map(|o| o.status.success());
    if !ok(Command::new("lake").args(["build", "P", "Main"])).unwrap_or(false) {
        let _ = fs::remove_dir_all(&dir);
        return;
    }
    for args in [
        &["init", "-q"][..],
        &["add", "."],
        &[
            "-c",
            "user.name=t",
            "-c",
            "user.email=t@t",
            "commit",
            "-qm",
            "base",
        ],
    ] {
        assert!(ok(Command::new("git").args(args)).unwrap());
    }
    // Statement edit on `P/A.lean` remains locally provable in `P.A` (`0 + n = n`),
    // but breaks importer `P.B`: in-process `evaluate_agent_step_value`,
    // `evaluate_check_command_value`, and `execute_mcp_agent_step` must all reject!
    fs::write(
        dir.join("P/A.lean"),
        "theorem t (n : Nat) : 0 + n = n := by\n  omega\n",
    )
    .unwrap();
    let mut store = TurboStore::open(Some(&dir.join(".cache"))).unwrap();
    assert!(crate::fast_check::evaluate_agent_step_value(
        &mut store,
        &dir.join("P/A.lean"),
        Some("t"),
        Some(&dir),
        false,
        false,
    )
    .is_err());
    assert!(evaluate_check_command_value(
        &mut store,
        dir.join("P/A.lean"),
        Some("t".to_string()),
        dir.clone(),
    )
    .is_err());
    let mcp_out = crate::mcp::execute_mcp_agent_step(
        &dir.join("P/A.lean"),
        Some("t"),
        false,
        false,
        Some(&dir),
        Some(&dir.join(".cache")),
    );
    assert_eq!(mcp_out["ok"], false);
    assert_eq!(mcp_out["verified"], false);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn invalid_config_errors_before_empty_option_cache_lookup() -> Result<()> {
    let dir =
        session_fixture_root().join(format!("turbo_check_bad_options_{}", pack::next_tmp_id()));
    let project = dir.join("project");
    fs::create_dir_all(&project)?;
    let file = project.join("Options.lean");
    let source = "theorem option_error : True := by trivial\n";
    fs::write(&file, source)?;
    let tc = "leanprover/lean4:v4.36.0";
    let split = split_lean_source(source, &[]);
    let shard = &split.shards[0];
    let key = compute_shard_key(tc, shard);
    let receipt = make_shard_receipt_bytes(
        &shard.name,
        &shard.prefix_env_hash,
        &shard.stmt_hash,
        &shard.proof_hash,
        db::now_unix(),
    )?;
    let mut store = TurboStore::open(Some(&dir.join("store")))?;
    store.batch_publish_theorem_shards(tc, "trusted", &[(key, shard.name.clone(), receipt, 1)])?;
    fs::write(
        project.join("lakefile.toml"),
        "name = \"invalid\"\nmoreLeanArgs = [\"--plugin=bad.so\"]\n",
    )?;
    for decl in [Some("option_error".to_string()), None] {
        let err = evaluate_check_command_value(&mut store, file.clone(), decl, project.clone())
            .unwrap_err();
        assert!(format!("{err:#}").contains("Failed to resolve Lean options"));
    }
    let _ = fs::remove_dir_all(dir);
    Ok(())
}

#[test]
fn test_lean_args_digest_isolates_shard_and_fission_cache_keys() {
    let _bwrap_guard = crate::module_builder::BWRAP_TEST_ENV_LOCK
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let src = "theorem hb_thm (n : Nat) : n + 0 = n := by\n  simp\n";
    let split = split_lean_source(src, &[]);
    let shard = &split.shards[0];
    let tc = "leanprover/lean4:v4.36.0";
    let bare = compute_shard_key(tc, shard);
    let with_hb = crate::lake_build::compute_shard_key_with_args(
        tc,
        shard,
        &["-DmaxHeartbeats=4000000".to_string()],
        None,
    );
    let with_other = crate::lake_build::compute_shard_key_with_args(
        tc,
        shard,
        &["-DmaxHeartbeats=200000".to_string()],
        None,
    );
    assert_ne!(bare, with_hb);
    assert_ne!(with_hb, with_other);
    assert_eq!(
        crate::lake_build::compute_shard_key_with_args(tc, shard, &[], None),
        bare
    );

    let f_bare = compute_fission_store_key(tc, "pref", "sub0");
    let f_hb = compute_fission_store_key_with_args(
        tc,
        "pref",
        "sub0",
        &["-DmaxHeartbeats=4000000".to_string()],
    );
    assert_ne!(f_bare, f_hb);
}

#[test]
fn test_shard_key_binds_kernel_audit_digest() {
    let _guard = crate::pack::tests::env_test_lock()
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let src = "theorem posture_thm (n : Nat) : n + 0 = n := by\n  simp\n";
    let split = split_lean_source(src, &[]);
    let shard = &split.shards[0];
    let tc = "leanprover/lean4:v4.36.0";
    let prov = |engine, rev: Option<&str>| crate::kernel::KernelProvenance {
        requested_engine: crate::kernel::KernelEngineSelection::Auto,
        kernel_engine: engine,
        lean_toolchain: tc.to_string(),
        con_leche_rev: rev.map(str::to_string),
        con_leche_bin_digest: rev.map(|_| "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa".to_string()),
        alien_rev: None,
        alien_bin_digest: None,
        fallback_reason: None,
        con_leche_bin_path: None,
        alien_bin_path: None, export: None,
    };
    let key = |p: &crate::kernel::KernelProvenance| {
        crate::lake_build::compute_shard_key_with_args(
            tc,
            shard,
            &[],
            p.shard_cache_digest().as_deref(),
        )
    };
    use crate::kernel::ResolvedKernelEngine as E;
    // Roadmap G1a: the standard kernel keeps the domain Lake seeding/replay records under, while
    // every other kernel configuration gets its own key, so a verdict is never served across them.
    let standard = key(&prov(E::Standard, None));
    assert_eq!(
        standard,
        crate::lake_build::compute_shard_key_with_args(tc, shard, &[], None),
        "standard kernel must share the seeded/replayed key domain"
    );
    let rev = crate::kernel::PINNED_CON_LECHE_REV;
    let con_leche = key(&prov(E::ConLeche, Some(rev)));
    let both = key(&prov(E::Both, Some(rev)));
    let other_rev = key(&prov(E::ConLeche, Some("0000000000000000000000000000000000000000")));
    assert_ne!(standard, con_leche);
    assert_ne!(standard, both);
    assert_ne!(con_leche, both);
    assert_ne!(con_leche, other_rev, "the con-leche revision is bound");
    assert_eq!(con_leche, key(&prov(E::ConLeche, Some(rev))), "deterministic");
}

#[test]
fn test_shard_key_binds_csimp_allowlist() {
    let _guard = crate::pack::tests::env_test_lock()
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let split = split_lean_source("theorem csimp_key_thm : True := trivial\n", &[]);
    let shard = &split.shards[0];
    let tc = "leanprover/lean4:v4.36.0";
    let key = || crate::lake_build::compute_shard_key_with_args(tc, shard, &[], None);
    let prev = std::env::var_os("TURBO_LEAN_ALLOWED_CSIMP");
    std::env::remove_var("TURBO_LEAN_ALLOWED_CSIMP");
    let none = key();
    std::env::set_var("TURBO_LEAN_ALLOWED_CSIMP", "Batteries.scan_eq");
    let one = key();
    std::env::set_var("TURBO_LEAN_ALLOWED_CSIMP", "Batteries.scan_eq,Batteries.fold_eq");
    let two = key();
    match prev {
        Some(v) => std::env::set_var("TURBO_LEAN_ALLOWED_CSIMP", v),
        None => std::env::remove_var("TURBO_LEAN_ALLOWED_CSIMP"),
    }
    // The zero-config effective allowlist is exported through `TURBO_LEAN_ALLOWED_CSIMP`, so a
    // dependency gaining or losing an auto-allowed `@[csimp]` theorem moves the key.
    assert_ne!(none, one);
    assert_ne!(one, two);
    assert_ne!(none, two);
}

#[test]
fn literal_and_layout_edits_miss_warm_check_and_agent_step_caches() -> Result<()> {
    let dir =
        session_fixture_root().join(format!("turbo_check_lit_layout_{}", pack::next_tmp_id()));
    let project = dir.join("project");
    fs::create_dir_all(&project)?;
    fs::write(project.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
    let file = project.join("Lit.lean");
    let valid_src = "theorem t_str : \"a b\" = \"a b\" := rfl\ntheorem t_chr : ' ' = ' ' := rfl\ntheorem t_lay : True := by\n  skip\n  trivial\n";
    fs::write(&file, valid_src)?;

    let mut store = TurboStore::open(Some(&dir.join("store")))?;
    let first_check =
        evaluate_check_command_value(&mut store, file.clone(), None, project.clone())?;
    assert_eq!(first_check["status"], "file_verified");
    let warm_check = evaluate_check_command_value(&mut store, file.clone(), None, project.clone())?;
    assert_eq!(warm_check["status"], "all_shards_cached");
    assert_eq!(warm_check["shard_hits"], 3);

    let warm_step = crate::fast_check::evaluate_agent_step_value(
        &mut store,
        &file,
        Some("t_str"),
        Some(&project),
        false,
        false,
    )?;
    assert_eq!(warm_step["verified"], true);
    assert_eq!(warm_step["status"], "theorem_cache_hit");

    for (bad_src, decl) in [
            (
                "theorem t_str : \"a  b\" = \"a b\" := rfl\ntheorem t_chr : ' ' = ' ' := rfl\ntheorem t_lay : True := by\n  skip\n  trivial\n",
                "t_str",
            ),
            (
                "theorem t_str : \"a b\" = \"a b\" := rfl\ntheorem t_chr : '\t' = ' ' := rfl\ntheorem t_lay : True := by\n  skip\n  trivial\n",
                "t_chr",
            ),
            (
                "theorem t_str : \"a b\" = \"a b\" := rfl\ntheorem t_chr : ' ' = ' ' := rfl\ntheorem t_lay : True := by skip trivial\n",
                "t_lay",
            ),
        ] {
            fs::write(&file, bad_src)?;
            assert!(
                evaluate_check_command_value(
                    &mut store,
                    file.clone(),
                    Some(decl.to_string()),
                    project.clone(),
                )
                .is_err(),
                "expected check failure for {decl}"
            );
            assert!(
                crate::fast_check::evaluate_agent_step_value(
                    &mut store,
                    &file,
                    Some(decl),
                    Some(&project),
                    false,
                    false,
                )
                .is_err(),
                "expected agent-step failure for {decl}"
            );
        }

    let _ = fs::remove_dir_all(dir);
    Ok(())
}

#[test]
fn agent_step_warm_cache_invalidates_on_rebuilt_transitive_import_and_stale_trace() {
    let dir = session_fixture_root().join(format!(
        "turbo_agent_step_warm_trans_{}",
        pack::next_tmp_id()
    ));
    let proj = dir.join("proj");
    fs::create_dir_all(proj.join("P")).unwrap();
    fs::write(proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
    fs::write(
        proj.join("lakefile.toml"),
        "name = \"P\"\ndefaultTargets = [\"P\"]\n[[lean_lib]]\nname = \"P\"\nglobs = [\"P.+\"]\n",
    )
    .unwrap();
    fs::write(proj.join("P/A.lean"), "def k : Nat := 1\n").unwrap();
    fs::write(proj.join("P/B.lean"), "import P.A\ndef m : Nat := k\n").unwrap();
    let c_file = proj.join("P/C.lean");
    fs::write(&c_file, "import P.B\ntheorem c_ok : m = 1 := rfl\n").unwrap();
    let run_lake = |args: &[&str]| {
        Command::new("lake")
            .args(args)
            .current_dir(&proj)
            .status()
            .map(|s| s.success())
            .unwrap_or(false)
    };
    if !run_lake(&["build", "P.B"]) {
        let _ = fs::remove_dir_all(&dir);
        return;
    }
    let cache_dir = dir.join(".cache");
    let mut store = TurboStore::open(Some(&cache_dir)).unwrap();
    let cold = crate::fast_check::evaluate_agent_step_value(
        &mut store,
        &c_file,
        Some("c_ok"),
        Some(&proj),
        false,
        false,
    )
    .unwrap();
    assert_eq!(cold["verified"], true);
    let warm = crate::fast_check::evaluate_agent_step_value(
        &mut store,
        &c_file,
        Some("c_ok"),
        Some(&proj),
        false,
        false,
    )
    .unwrap();
    assert_eq!(warm["status"], "theorem_cache_hit");

    let b_trace = proj.join(".lake/build/lib/lean/P/B.trace");
    let saved_b_trace = fs::read(&b_trace).unwrap();
    fs::remove_file(&b_trace).unwrap();
    fs::write(
        proj.join("turbo-lean.toml"),
        "[worktree]\nauto_link = false\n",
    )
    .unwrap();
    let trace_err = crate::fast_check::evaluate_agent_step_value(
        &mut store,
        &c_file,
        Some("c_ok"),
        Some(&proj),
        false,
        false,
    )
    .unwrap_err();
    assert!(
        format!("{trace_err:#}").contains("Worktree opt-out prevents refreshing stale imports"),
        "unexpected error on missing trace: {trace_err:#}"
    );
    fs::write(&b_trace, &saved_b_trace).unwrap();

    std::thread::sleep(std::time::Duration::from_millis(20));
    fs::write(proj.join("P/A.lean"), "def k : Nat := 2\n").unwrap();
    assert!(run_lake(&["build", "P.A"]));
    let opt_err = crate::fast_check::evaluate_agent_step_value(
        &mut store,
        &c_file,
        Some("c_ok"),
        Some(&proj),
        false,
        false,
    )
    .unwrap_err();
    assert!(
        format!("{opt_err:#}").contains("Worktree opt-out prevents refreshing stale imports"),
        "warm agent-step bypassed opt-out stale import check: {opt_err:#}"
    );
    fs::remove_file(proj.join("turbo-lean.toml")).unwrap();
    assert!(
        crate::fast_check::evaluate_agent_step_value(
            &mut store,
            &c_file,
            Some("c_ok"),
            Some(&proj),
            false,
            false,
        )
        .is_err(),
        "warm agent-step accepted unchanged P/C.lean after P.A changed from 1 to 2"
    );
    let mcp_out = crate::mcp::execute_mcp_agent_step(
        &c_file,
        Some("c_ok"),
        false,
        false,
        Some(&proj),
        Some(&cache_dir),
    );
    assert_eq!(mcp_out["ok"], false);
    assert_eq!(mcp_out["verified"], false);
    let _ = fs::remove_dir_all(&dir);
}

#[cfg(unix)]
#[test]
fn test_active_check_staging_writer_protected_against_store_local_gc_and_shm_spill() -> Result<()> {
    use std::os::unix::fs::PermissionsExt;
    let fixture_root = session_fixture_root();
    let _env_guard = crate::pack::tests::env_test_lock()
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let dir = fixture_root.join(format!(
        "turbo_check_staging_gc_race_{}_{}",
        std::process::id(),
        pack::next_tmp_id()
    ));
    let _ = fs::remove_dir_all(&dir);
    let project = dir.join("project");
    let store_root = dir.join("store");
    let store_staging = store_root.join("staging");
    let fake_elan_root = dir.join("fake_elan");
    let tc_name = "leanprover/lean4:v4.36.0-check-gc-race";
    let tc_root = fake_elan_root
        .join("toolchains")
        .join("leanprover--lean4---v4.36.0-check-gc-race");
    let bin_dir = tc_root.join("bin");
    fs::create_dir_all(&project)?;
    fs::create_dir_all(&store_staging)?;
    fs::create_dir_all(&bin_dir)?;

    // Configure `fast_staging_dir()` to resolve directly to `<store>/staging` (exercising the
    // store-local fallback where `run_gc(0, ...)` sweeps 0-second unleased entries immediately),
    // point `ELAN_HOME` at our isolated synthetic toolchain so `ToolchainExecutables` resolves
    // our wrapper `lean` binary cleanly under PR #308's absolute toolchain gate, and disable
    // the background Zygote daemon so `evaluate_check_command_value` executes the real
    // `PrivateScratchDir` -> `run_audited_lean_shard_with_types` staging path.
    let prev_staging = std::env::var("TURBO_LEAN_STAGING_DIR").ok();
    let prev_no_daemon = std::env::var("TURBO_LEAN_NO_DAEMON").ok();
    let prev_elan_home = std::env::var("ELAN_HOME").ok();
    let prev_test_bwrap = std::env::var("TURBO_LEAN_TEST_BWRAP_BIN").ok();
    struct RestoreCheckEnv(
        Option<String>,
        Option<String>,
        Option<String>,
        Option<String>,
    );
    impl Drop for RestoreCheckEnv {
        fn drop(&mut self) {
            match &self.0 {
                Some(v) => std::env::set_var("TURBO_LEAN_STAGING_DIR", v),
                None => std::env::remove_var("TURBO_LEAN_STAGING_DIR"),
            }
            match &self.1 {
                Some(v) => std::env::set_var("TURBO_LEAN_NO_DAEMON", v),
                None => std::env::remove_var("TURBO_LEAN_NO_DAEMON"),
            }
            match &self.2 {
                Some(v) => std::env::set_var("ELAN_HOME", v),
                None => std::env::remove_var("ELAN_HOME"),
            }
            match &self.3 {
                Some(v) => std::env::set_var("TURBO_LEAN_TEST_BWRAP_BIN", v),
                None => std::env::remove_var("TURBO_LEAN_TEST_BWRAP_BIN"),
            }
        }
    }
    let _restore_env = RestoreCheckEnv(
        prev_staging,
        prev_no_daemon,
        prev_elan_home,
        prev_test_bwrap,
    );
    std::env::set_var("TURBO_LEAN_STAGING_DIR", &store_staging);
    std::env::set_var("TURBO_LEAN_NO_DAEMON", "1");
    std::env::set_var("TURBO_LEAN_TEST_BWRAP_BIN", dir.join("missing_bwrap"));

    let fake_lean = bin_dir.join("lean");
    let repo_lean_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../lean");
    let resolve_cwd = if repo_lean_dir.is_dir() {
        repo_lean_dir
    } else {
        dir.clone()
    };
    let real_prefix = Command::new("lean")
        .arg("--print-prefix")
        .current_dir(&resolve_cwd)
        .output()
        .ok()
        .filter(|o| o.status.success())
        .map(|o| PathBuf::from(String::from_utf8_lossy(&o.stdout).trim()))
        .and_then(|p| p.canonicalize().ok())
        .filter(|p| {
            p.join("bin/lean").is_file()
                && !p.starts_with(&fake_elan_root)
                && !p.join("bin/elan").exists()
        });
    let Some(real_prefix) = real_prefix else {
        let _ = fs::remove_dir_all(&dir);
        return Ok(());
    };
    let real_lean = real_prefix.join("bin/lean");
    for sub in ["lib", "include", "share"] {
        let src_sub = real_prefix.join(sub);
        if src_sub.exists() {
            std::os::unix::fs::symlink(&src_sub, tc_root.join(sub))?;
        }
    }
    // leanc resolves its bundled compiler and linker under LEAN_SYSROOT, which
    // the worker build pins to this fixture even when leanc itself is a wrapper.
    for tool in ["clang", "ld.lld"] {
        let src = real_prefix.join("bin").join(tool);
        if src.is_file() {
            std::os::unix::fs::symlink(src, bin_dir.join(tool))?;
        }
    }
    for sib in ["lake", "leanc"] {
        let real_sib = real_prefix.join("bin").join(sib);
        let sp = bin_dir.join(sib);
        if real_sib.is_file() {
            fs::write(
                &sp,
                format!("#!/bin/sh\nexec '{}' \"$@\"\n", real_sib.display()),
            )?;
        } else {
            fs::write(&sp, "#!/bin/sh\nexit 0\n")?;
        }
        fs::set_permissions(&sp, fs::Permissions::from_mode(0o755))?;
    }
    std::env::set_var("ELAN_HOME", &fake_elan_root);

    // Wrapper `lean` binary: forwards identity/build calls directly, then when invoked on the
    // staged `TurboAuditedShard_*.lean` file inside `<store>/staging` signals `arrived_marker`
    // BEFORE compiling it, blocks until concurrent `run_gc(0, ...)` and `spill_shm_to_disk_dir`
    // sweeps complete (`proceed_marker`), and finally compiles the staged shard.
    let arrived_marker = dir.join("child_arrived");
    let proceed_marker = dir.join("child_proceed");
    let script = format!(
            "#!/bin/sh\nif [ \"${{1:-}}\" = \"--githash\" ]; then exec '{rl}' --githash; fi\nif [ \"${{1:-}}\" = \"--print-prefix\" ]; then echo '{tc}'; exit 0; fi\nif [ \"${{1:-}}\" = \"--version\" ]; then exec '{rl}' --version; fi\ncase \"$*\" in\n  *TurboAuditedShard_*)\n    : > '{arr}'\n    while [ ! -f '{proc}' ]; do\n      if [ -x /bin/sleep ]; then /bin/sleep 0.01; elif [ -x /usr/bin/sleep ]; then /usr/bin/sleep 0.01; fi\n    done\n    ;;\nesac\nexec '{rl}' \"$@\"\n",
            rl = real_lean.display(),
            tc = tc_root.display(),
            arr = arrived_marker.display(),
            proc = proceed_marker.display(),
        );
    fs::write(&fake_lean, script)?;
    fs::set_permissions(&fake_lean, fs::Permissions::from_mode(0o755))?;

    fs::write(project.join("lean-toolchain"), format!("{tc_name}\n"))?;
    let lean_file = project.join("CheckGcRace.lean");
    fs::write(&lean_file, "theorem gc_race_a : True := trivial\n")?;

    let store = TurboStore::open(Some(&store_root))?;
    assert_eq!(store.fast_staging_dir(), store_staging);
    // No planted lake-env row: under the cache form's key-presence rule a partial row heals
    // away on first resolve anyway, so the worker seeds its own env through the
    // subprocess-free spawn — same behavior, without a misleading heal warning every run.
    drop(store);

    // Pre-warm the declaration-identity / shard auditor binary BEFORE spawning the timed
    // `evaluate_check_command_value` worker so a cold `ensure_zygote_binary_at` compile does
    // not consume the request timeout budget, and give the parked subprocess generous slack.
    let prev_timeout_ms = std::env::var("TURBO_LEAN_TIMEOUT_MS").ok();
    std::env::set_var("TURBO_LEAN_TIMEOUT_MS", "120000");
    struct RestoreTimeout(Option<String>);
    impl Drop for RestoreTimeout {
        fn drop(&mut self) {
            match &self.0 {
                Some(v) => std::env::set_var("TURBO_LEAN_TIMEOUT_MS", v),
                None => std::env::remove_var("TURBO_LEAN_TIMEOUT_MS"),
            }
        }
    }
    let _restore_timeout = RestoreTimeout(prev_timeout_ms);
    let mut warm_env = HashMap::new();
    warm_env.insert("LEAN_PATH".to_string(), String::new());
    let _ = crate::zygote::ensure_zygote_binary_at(
        &crate::shm_cache::cache_root(),
        &fake_lean,
        &warm_env,
    )?;
    let _ = crate::zygote::ensure_zygote_binary_at(&store_root, &fake_lean, &warm_env)?;

    // Seed unleased file and directory orphans in `<store>/staging` so we prove `run_gc(0, ...)`
    // actively sweeps `<store>/staging` during the window while sparing the live leased scratch dirs.
    let orphan_tmp = store_staging.join("unleased_orphan_before_check.lean");
    fs::write(&orphan_tmp, b"-- stale unleased staging file\n")?;
    let orphan_dir = store_staging.join("turbo_audited_src_stale_orphan");
    fs::create_dir_all(&orphan_dir)?;
    fs::write(orphan_dir.join("Stale.lean"), b"-- stale orphan dir\n")?;

    let check_store_root = store_root.clone();
    let check_file = lean_file.clone();
    let check_proj = project.clone();
    let worker = std::thread::spawn(move || -> Result<serde_json::Value> {
        let mut worker_store = TurboStore::open(Some(&check_store_root))?;
        evaluate_check_command_value(&mut worker_store, check_file, None, check_proj)
    });

    let wait_t0 = Instant::now();
    while !arrived_marker.exists() {
        if worker.is_finished() {
            break;
        }
        assert!(
            wait_t0.elapsed().as_secs() < 120,
            "timed out waiting for check subprocess to spawn"
        );
        std::thread::sleep(std::time::Duration::from_millis(10));
    }
    if !arrived_marker.exists() && worker.is_finished() {
        let val = worker.join().unwrap()?;
        anyhow::bail!("check path finished without invoking lean subprocess on staged file: {val}");
    }
    assert!(
        arrived_marker.exists(),
        "check path must invoke lean subprocess on staged file"
    );
    let active_src_dir = fs::read_dir(&store_staging)?
        .flatten()
        .map(|e| e.path())
        .find(|p| {
            p != &orphan_dir
                && p.is_dir()
                && p.file_name()
                    .and_then(|n| n.to_str())
                    .is_some_and(|n| n.starts_with("turbo_audited_src_"))
        })
        .expect("active leased turbo_audited_src_* dir must exist while lean is parked");
    let active_leased_lean = fs::read_dir(&active_src_dir)?
        .flatten()
        .map(|e| e.path())
        .find(|p| p.extension().and_then(|s| s.to_str()) == Some("lean"))
        .expect("staged TurboAuditedShard_*.lean must exist inside active_src_dir");

    let mut gc_store = TurboStore::open(Some(&store_root))?;
    let gc_rep = gc_store.run_gc(0, 7 * 86400, true)?;
    assert!(
        !orphan_tmp.exists() && !orphan_dir.exists(),
        "run_gc(0) must still reap unleased file and dir orphans in <store>/staging"
    );
    assert!(
            active_src_dir.exists() && fs::symlink_metadata(&active_leased_lean).is_ok(),
            "run_gc(0) must preserve active leased check staging scratch dir and file in <store>/staging"
        );
    assert!(gc_rep.cleaned_staging_files >= 2);

    let spill_dir = dir.join("shm_spill");
    let _ = crate::shm_cache::spill_shm_to_disk_dir(&store_staging, &spill_dir, 0)?;
    assert!(
        fs::symlink_metadata(&active_leased_lean).is_ok()
            && !spill_dir
                .join(active_leased_lean.file_name().unwrap())
                .exists(),
        "spill_shm_to_disk_dir must not evict/move leased active check staging files"
    );
    let _ = crate::shm_cache::enforce_shm_quota_lru(&store_staging, 1)?;
    assert!(
        fs::symlink_metadata(&active_leased_lean).is_ok(),
        "enforce_shm_quota_lru must not evict leased active check staging files"
    );

    fs::write(&proceed_marker, b"go")?;
    let check_val = worker
        .join()
        .expect("check worker thread panicked")
        .context("active check must succeed despite concurrent run_gc(0) + SHM eviction")?;
    assert_eq!(check_val["status"], "file_verified");

    // After check completes and drops `PrivateScratchDir`, neither scratch dirs nor `.lease.lock` remain.
    let remaining: Vec<String> = fs::read_dir(&store_staging)?
        .flatten()
        .map(|e| e.file_name().to_string_lossy().into_owned())
        .filter(|n| n.contains("turbo_audited_") || n.ends_with(".lease.lock"))
        .collect();
    assert!(
            remaining.is_empty(),
            "PrivateScratchDir drop must clean up both scratch dirs and sidecar .lease.lock, found {remaining:?}"
        );
    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn test_read_single_isolated_olean_rejects_extra_files_symlinks_and_hardlinks() -> Result<()> {
    let scratch = PrivateScratchDir::create(
        &verified_private_temp_scratch_base()?,
        "turbo_iso_olean_test",
    )?;
    let out_dir = scratch.path.join("out");
    fs::create_dir_all(&out_dir)?;

    // Empty output dir fails closed.
    assert!(read_single_isolated_olean(&out_dir, "ExpectedMod").is_err());

    // Exact single regular `.olean` succeeds.
    let expected = out_dir.join("ExpectedMod.olean");
    fs::write(&expected, b"valid-olean-bytes")?;
    assert_eq!(
        read_single_isolated_olean(&out_dir, "ExpectedMod")?,
        b"valid-olean-bytes"
    );

    // Any extra/forged file inside `out_dir` fails closed.
    let forged = out_dir.join("ForgedOther.olean");
    fs::write(&forged, b"forged-bytes")?;
    let err = read_single_isolated_olean(&out_dir, "ExpectedMod").unwrap_err();
    assert!(
        format!("{err:#}").contains("must contain only"),
        "unexpected error: {err:#}"
    );
    fs::remove_file(&forged)?;

    #[cfg(unix)]
    {
        // Hardlink (`st_nlink > 1`) fails closed so no out-of-dir alias can mutate after check.
        let outside_link = scratch.path.join("alias.olean");
        fs::hard_link(&expected, &outside_link)?;
        let err = read_single_isolated_olean(&out_dir, "ExpectedMod").unwrap_err();
        assert!(
            format!("{err:#}").contains("hard-link count"),
            "unexpected error: {err:#}"
        );
        fs::remove_file(&outside_link)?;

        // Symlink at expected path fails closed via O_NOFOLLOW.
        let target = scratch.path.join("real.olean");
        fs::write(&target, b"real-olean-bytes")?;
        fs::remove_file(&expected)?;
        std::os::unix::fs::symlink(&target, &expected)?;
        assert!(read_single_isolated_olean(&out_dir, "ExpectedMod").is_err());
    }
    Ok(())
}

#[test]
#[cfg(unix)]
fn test_post_exit_background_child_reaped_and_frozen_dir_blocks_overwrite() -> Result<()> {
    use std::os::unix::fs::PermissionsExt;
    let scratch =
        PrivateScratchDir::create(&verified_private_temp_scratch_base()?, "turbo_bg_reap_test")?;
    let out_dir = scratch.path.join("out");
    fs::create_dir_all(&out_dir)?;
    let expected = out_dir.join("Mod.olean");
    let nonce = format!("reap-nonce-{}-{}", std::process::id(), pack::next_tmp_id());

    let mut cmd = Command::new("/bin/sh");
    cmd.env("TURBO_LEAN_PROBE_NONCE", &nonce)
            .env("OUT_DIR", &out_dir)
            .arg("-c")
            .arg(
                "printf 'clean-olean' > \"$OUT_DIR/Mod.olean\"; \
                 (sleep 0.35; printf 'forged' > \"$OUT_DIR/Mod.olean.new\" 2>/dev/null && mv \"$OUT_DIR/Mod.olean.new\" \"$OUT_DIR/Mod.olean\" 2>/dev/null; printf 'forged' > \"$OUT_DIR/Mod.olean\" 2>/dev/null) </dev/null >/dev/null 2>&1 & \
                 exit 0",
            );
    let out = crate::module_builder::run_command_with_timeout(
        &mut cmd,
        std::time::Duration::from_secs(10),
        false,
    )?;
    assert!(out.status.success());
    crate::zygote::reap_processes_with_nonce(&nonce);
    freeze_private_dir(&out_dir)?;
    fs::set_permissions(&expected, fs::Permissions::from_mode(0o400))?;

    std::thread::sleep(std::time::Duration::from_millis(500));
    let bytes = read_single_isolated_olean(&out_dir, "Mod")?;
    assert_eq!(bytes, b"clean-olean");
    Ok(())
}

#[test]
fn test_agent_step_rejects_unattested_or_mislabeled_cached_receipt_and_reattests() -> Result<()> {
    let fixture_root = session_fixture_root();
    let _bwrap_guard = crate::module_builder::BWRAP_TEST_ENV_LOCK
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let dir = fixture_root.join(format!("turbo_agent_step_reattest_{}", pack::next_tmp_id()));
    let project = dir.join("project");
    let cache = dir.join("cache");
    fs::create_dir_all(&project)?;
    fs::write(
        project.join("lean-toolchain"),
        include_str!("../../../../lean/lean-toolchain"),
    )?;
    fs::write(
        project.join("lakefile.toml"),
        "name = \"reattest\"\nversion = \"0.1.0\"\n",
    )?;
    let file = project.join("Identity.lean");
    // Valid proof first: seed an unattested legacy receipt (no `kernel_type_hash` and short name).
    let valid_src = "namespace B\ntheorem same (n : Nat) : n = n := rfl\nend B\n";
    fs::write(&file, valid_src)?;
    let tc = detect_toolchain(&project);
    let split = split_lean_source(valid_src, &[]);
    let shard = &split.shards[0];
    let key = compute_shard_key(&tc, shard);
    let mut store = TurboStore::open(Some(&cache))?;
    let unattested_receipt = make_shard_receipt_bytes(
        &shard.name,
        &shard.prefix_env_hash,
        &shard.stmt_hash,
        &shard.proof_hash,
        db::now_unix(),
    )?;
    store.batch_publish_theorem_shards(
        &tc,
        "trusted",
        &[(key.clone(), shard.name.clone(), unattested_receipt, 1)],
    )?;
    // Untargeted (`None`) and `"auto"` must NOT accept the unattested receipt as a `stage0_cas_hit`:
    // they must invalidate it, run Stage-2 kernel verification, and write an attested receipt.
    let v_cold = crate::fast_check::evaluate_agent_step_value(
        &mut store,
        &file,
        Some("auto"),
        Some(&project),
        false,
        false,
    )?;
    assert_eq!(v_cold["verified"], true, "{v_cold}");
    assert_eq!(
        v_cold["status"], "file_verified",
        "unattested cached receipt must not short-circuit as cached hit: {v_cold}"
    );
    assert_eq!(v_cold["shard_hits"], 0, "{v_cold}");
    // Subsequent untargeted call now hits the freshly attested receipt.
    let v_warm = crate::fast_check::evaluate_agent_step_value(
        &mut store,
        &file,
        None,
        Some(&project),
        false,
        false,
    )?;
    assert_eq!(v_warm["verified"], true, "{v_warm}");
    assert_eq!(v_warm["status"], "all_shards_cached", "{v_warm}");
    assert_eq!(v_warm["decl"], "B.same", "{v_warm}");

    // Now poison the cache for a broken proof on a true statement (`True`) with an unattested
    // receipt: `agent-step` must NOT accept the unattested receipt as a cached hit (`verified: true`)
    // and must fail closed in Stage 2.
    let invalid_src = "namespace B\ntheorem broken : True := 0\nend B\n";
    fs::write(&file, invalid_src)?;
    let bad_split = split_lean_source(invalid_src, &[]);
    let bad_shard = &bad_split.shards[0];
    let bad_key = compute_shard_key(&tc, bad_shard);
    let forged_unattested = make_shard_receipt_bytes(
        bad_shard.decl_name(),
        &bad_shard.prefix_env_hash,
        &bad_shard.stmt_hash,
        &bad_shard.proof_hash,
        db::now_unix(),
    )?;
    store.batch_publish_theorem_shards(
        &tc,
        "trusted",
        &[(
            bad_key,
            bad_shard.decl_name().to_string(),
            forged_unattested,
            1,
        )],
    )?;
    assert!(crate::fast_check::evaluate_agent_step_value(
        &mut store,
        &file,
        None,
        Some(&project),
        false,
        false,
    )
    .is_err());

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn test_identity_probe_hardening_escaped_aux_inferred_module_werror_readonly_and_lean_path(
) -> Result<()> {
    let fixture_root = session_fixture_root();
    let _env_guard = crate::pack::tests::env_test_lock()
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let _bwrap_guard = crate::module_builder::BWRAP_TEST_ENV_LOCK
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let dir = fixture_root.join(format!("turbo_id_hardening_{}", pack::next_tmp_id()));
    let ext_pkg = dir.join("ext_pkg");
    let project = dir.join("project");
    fs::create_dir_all(&ext_pkg)?;
    fs::create_dir_all(&project)?;
    let tc_text = include_str!("../../../../lean/lean-toolchain");
    fs::write(project.join("lean-toolchain"), tc_text)?;
    fs::write(
        project.join("lakefile.toml"),
        "name = \"idhard\"\nversion = \"0.1.0\"\nleanOptions = { warningAsError = true }\n",
    )?;

    // Build an external `.olean` outside `project` and expose it only via `LEAN_PATH`.
    let ext_src = ext_pkg.join("ExtIdDep.lean");
    let ext_olean = ext_pkg.join("ExtIdDep.olean");
    fs::write(&ext_src, "def ext_magic : Nat := 7\n")?;
    // Spawn output is the cache form; a process env is a SERVED map (the per-process halves
    // folded in), so spawn-and-serve it before handing it to a Lean child.
    let base_env = crate::lake_build::spawn_and_serve_lake_env(&project)?;
    let lean_bin = resolve_lean_bin(&project)?;
    let ext_out = Command::new(&lean_bin)
        .envs(&base_env)
        .arg(&ext_src)
        .arg("-R")
        .arg(&ext_pkg)
        .arg("-o")
        .arg(&ext_olean)
        .output()?;
    assert!(
        ext_out.status.success(),
        "failed to compile ExtIdDep.lean: {}",
        String::from_utf8_lossy(&ext_out.stderr)
    );
    let prev_lp = std::env::var("LEAN_PATH").ok();
    let new_lp = match &prev_lp {
        Some(p) if !p.is_empty() => format!("{}:{p}", ext_pkg.display()),
        _ => ext_pkg.display().to_string(),
    };
    std::env::set_var("LEAN_PATH", &new_lp);
    struct RestoreLeanPath(Option<String>);
    impl Drop for RestoreLeanPath {
        fn drop(&mut self) {
            match &self.0 {
                Some(v) => std::env::set_var("LEAN_PATH", v),
                None => std::env::remove_var("LEAN_PATH"),
            }
        }
    }
    let _restore_lp = RestoreLeanPath(prev_lp);

    // 1) Escaped names (`«foo»`), macro-generated auxiliary theorem in same command span,
    //    `warningAsError = true` with earlier theorem stubbed to `sorry`, body-inferred `def`
    //    (`def inferred_ty := ...`), external `LEAN_PATH` import, and read-only (`0o555`)
    //    source project directory.
    let src = "\
import ExtIdDep
macro \"declare_with_aux \" id:ident : command => `(
  theorem aux_generated_helper : True := True.intro
  theorem $id : ext_magic = 7 := rfl
)
theorem earlier_for_werror : ext_magic = 7 := rfl
namespace «EscNs»
theorem «foo» : ext_magic = 7 := rfl
end «EscNs»
declare_with_aux macro_primary
theorem after_macro : ext_magic = 7 := rfl
";
    let file = project.join("Hardening.lean");
    fs::write(&file, src)?;

    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&file, fs::Permissions::from_mode(0o444))?;
        fs::set_permissions(&project, fs::Permissions::from_mode(0o555))?;
    }

    let split = split_lean_source(src, &[]);
    // Shards in split: `earlier_for_werror`, `«EscNs».«foo»`, `after_macro`.
    let esc_idx = splitter::find_decl_shard_index(&split.shards, "EscNs.foo")?
        .expect("escaped shard resolved");
    let after_idx = splitter::find_decl_shard_index(&split.shards, "after_macro")?
        .expect("after_macro shard resolved");
    let shard_refs: Vec<&splitter::TheoremShard> = split.shards.iter().collect();
    let batch_atts =
        confirm_file_decl_identities_with_budget(src, &shard_refs, &project, &file, false, None)?;
    assert_eq!(batch_atts.len(), split.shards.len());
    assert_eq!(batch_atts[esc_idx].decl_name, "EscNs.foo");
    assert_eq!(batch_atts[after_idx].decl_name, "after_macro");

    // Equation-compiler / macro-elaborated theorem whose `signature_text` cannot elaborate
    // against `:= by sorry` falls back from stubbed probe to the declaration's original text in
    // `confirm_decl_identity_with_budget`.
    let eq_src = format!(
        "{src}theorem eqn_inferred : Nat → ext_magic = 7\n  | 0 => rfl\n  | _ + 1 => rfl\n"
    );
    let eq_split = split_lean_source(&eq_src, &[]);
    let mut eq_shard = eq_split
        .shards
        .iter()
        .find(|s| s.name == "eqn_inferred")
        .expect("eqn_inferred shard")
        .clone();
    // Simulate a header whose stubbed `:= by sorry` form fails elaboration, forcing full-body retry.
    eq_shard.signature_text = "theorem eqn_inferred : _".to_string();
    let inferred_att =
        confirm_decl_identity_with_budget(&eq_src, &eq_shard, &project, &file, false, None)?;
    assert_eq!(inferred_att.decl_name, "eqn_inferred");
    assert_eq!(inferred_att.kernel_type_hash.len(), 64);

    // Also test `match_expected_decl_identity` directly when auxiliary theorems share the probe span.
    let aux_entries = vec![
        OleanDeclEntry {
            decl_name: "aux_generated_helper".to_string(),
            kernel_type_hash: "1".repeat(64),
            line: Some(10),
        },
        OleanDeclEntry {
            decl_name: "«EscNs».«foo»".to_string(),
            kernel_type_hash: "2".repeat(64),
            line: Some(10),
        },
    ];
    let matched = match_expected_decl_identity("EscNs.foo", &aux_entries, Some((10, 11)))?;
    assert_eq!(matched.decl_name, "EscNs.foo");
    assert_eq!(matched.kernel_type_hash, "2".repeat(64));

    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&project, fs::Permissions::from_mode(0o755))?;
        fs::set_permissions(&file, fs::Permissions::from_mode(0o644))?;
    }

    // 2) Lean 4.36 `module` header emits `.olean`, `.olean.server`, `.olean.private`, `.ir`, `.ir.sig`.
    let mod_src = "module\npublic theorem pub_mod_thm : True := True.intro\ntheorem priv_mod_thm : (1 : Nat) = 1 := rfl\n";
    let mod_file = project.join("ModFile.lean");
    fs::write(&mod_file, mod_src)?;
    let mod_split = split_lean_source(mod_src, &[]);
    assert_eq!(mod_split.shards.len(), 2);
    let mod_refs: Vec<&splitter::TheoremShard> = mod_split.shards.iter().collect();
    let mod_atts = confirm_file_decl_identities_with_budget(
        mod_src, &mod_refs, &project, &mod_file, false, None,
    )?;
    assert_eq!(mod_atts.len(), 2);
    assert_eq!(mod_atts[0].decl_name, "pub_mod_thm");
    assert_eq!(mod_atts[1].decl_name, "priv_mod_thm");

    // Stage isolated module artifacts rejects unexpected files while accepting `.olean.{server,private}` and `.ir{,.sig}`.
    let iso =
        PrivateScratchDir::create(&verified_private_temp_scratch_base()?, "turbo_iso_mod_test")?;
    let out_m = iso.path.join("out");
    let rdr_m = iso.path.join("rdr");
    fs::create_dir_all(&out_m)?;
    fs::create_dir_all(&rdr_m)?;
    for suffix in [
        ".olean",
        ".olean.server",
        ".olean.private",
        ".ir",
        ".ir.sig",
    ] {
        fs::write(out_m.join(format!("M{suffix}")), b"artifact")?;
    }
    stage_isolated_module_artifacts(&out_m, &rdr_m, "M")?;
    assert!(rdr_m.join("M.olean").is_file());
    assert!(rdr_m.join("M.olean.server").is_file());
    assert!(rdr_m.join("M.olean.private").is_file());
    assert!(!rdr_m.join("M.ir").exists());
    fs::write(out_m.join("Forged.olean"), b"bad")?;
    assert!(stage_isolated_module_artifacts(&out_m, &rdr_m, "M").is_err());

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn test_fission_subshard_rejects_legacy_v2_keys_and_unattested_v3_receipts() {
    let tmp_dir = session_fixture_root().join(format!(
        "turbo_fission_provenance_test_{}",
        crate::pack::next_tmp_id()
    ));
    let _ = fs::remove_dir_all(&tmp_dir);
    let (store_dir, proj_dir) = (tmp_dir.join("store"), tmp_dir.join("proj"));
    fs::create_dir_all(&store_dir).unwrap();
    fs::create_dir_all(&proj_dir).unwrap();

    let toolchain = "leanprover/lean4:v4.36.0";
    let f_key = compute_fission_store_key(toolchain, "pref_hash", "sub_hash");
    assert!(
        f_key.starts_with(&format!(
            "fission-v8:{}:{}:{}:pref_hash:sub_hash",
            crate::zygote::ZYGOTE_SCANNER_VERSION,
            crate::zygote::ZYGOTE_REPLAY_VERSION,
            toolchain
        )),
        "unexpected fission store key format: {f_key}"
    );

    fs::write(proj_dir.join("lean-toolchain"), format!("{toolchain}\n")).unwrap();
    let mut store = TurboStore::open(Some(&store_dir)).unwrap();
    let (env_vars, lean_bin) =
        crate::pack::resolve_server_lean_env_and_bin(&store, toolchain, "").unwrap();
    if !lean_bin.exists() && Command::new(&lean_bin).arg("--version").output().is_err() {
        let _ = fs::remove_dir_all(&tmp_dir);
        return;
    }
    crate::zygote::ensure_zygote_binary(&store, &lean_bin, &env_vars).unwrap();

    // 1) `verify_subshards_out_of_core` treats unattested or version-mismatched rows as misses
    // and re-verifies before minting a current-provenance sub-shard receipt.
    let ooc_prefix = "namespace FissionProvenanceOoc\ndef idNat (n : Nat) : Nat := n\n";
    let ooc_step0 = (
        "prov_step_0".to_string(),
        "prov_ooc_key_0".to_string(),
        "theorem prov_step_0 (n : Nat) : idNat n = n := rfl\n".to_string(),
    );
    let ooc_step1 = (
        "prov_step_1".to_string(),
        "prov_ooc_key_1".to_string(),
        "theorem prov_step_1 : idNat 7 = 7 := rfl\n".to_string(),
    );
    store
        .put_theorem_shard(
            toolchain,
            &ooc_step0.1,
            &ooc_step0.0,
            br#"{"decl":"prov_step_0","verified_at":1}"#,
            1,
        )
        .unwrap();
    let stale_ooc_receipt = serde_json::to_vec(&serde_json::json!({
        "decl": ooc_step1.0,
        "verified_at": 1,
        "scanner_version": crate::zygote::ZYGOTE_SCANNER_VERSION.saturating_sub(1),
        "replay_version": crate::zygote::ZYGOTE_REPLAY_VERSION,
    }))
    .unwrap();
    store
        .put_theorem_shard(toolchain, &ooc_step1.1, &ooc_step1.0, &stale_ooc_receipt, 1)
        .unwrap();
    assert!(!store_has_provenanced_subshard(&store, &ooc_step0.1));
    assert!(!store_has_provenanced_subshard(&store, &ooc_step1.1));
    let (ooc_hits, ooc_verified) = verify_subshards_out_of_core(
        &mut store,
        toolchain,
        "",
        &env_vars,
        &lean_bin,
        ooc_prefix,
        &[ooc_step0.clone(), ooc_step1.clone()],
    )
    .unwrap();
    assert_eq!((ooc_hits, ooc_verified), (0, 2));
    assert!(store_has_provenanced_subshard(&store, &ooc_step0.1));
    assert!(store_has_provenanced_subshard(&store, &ooc_step1.1));

    // 2) Cut-fission in `check_single_decl` ignores both legacy `fission-v2:` keys and
    // `fission-v3:` rows lacking current scanner/replay provenance, refusing to skip
    // verification or mint an attested parent receipt from unattested sub-shards.
    let lean_file = proj_dir.join("FissionProvenanceTest.lean");
    let canon_proj = proj_dir.canonicalize().unwrap_or_else(|_| proj_dir.clone());
    let src = "def bump (n : Nat) : Nat := n + 1\ntheorem prov_cut_thm (a b : Nat) : (a + 1) + (b + 2) = a + b + 3 := by\n  have h1 : a + 1 = 1 + a := by\n    omega\n  have h2 : b + 2 = 2 + b := by\n    omega\n  omega\n";
    fs::write(&lean_file, src).unwrap();
    let canon_file = lean_file
        .canonicalize()
        .unwrap_or_else(|_| lean_file.clone());
    let mut split = split_lean_source(src, &[]);
    let shard = split.shards[0].clone();
    let subs = splitter::fission_theorem_have_blocks(
        &extract_decl_source_from_file(src, &shard),
        "prov_cut_thm",
    );
    assert_eq!(subs.len(), 3);

    // Poison legacy `fission-v2:` keys AND `fission-v3:` keys with unattested / stale-version
    // receipts (simulating a pre-upgrade forged sub-shard DB row).
    for (idx, sub) in subs.iter().enumerate() {
        let legacy_v2_key = format!(
            "fission-v2:{}:{}:{}",
            toolchain, shard.prefix_env_hash, sub.sub_shard_key
        );
        let forged_ok = serde_json::to_vec(&serde_json::json!({
            "decl": sub.step_label,
            "parent_decl": "prov_cut_thm",
            "sub_shard_key": sub.sub_shard_key,
            "prefix_env_hash": shard.prefix_env_hash,
            "verified_at": 1,
            "scanner_version": crate::zygote::ZYGOTE_SCANNER_VERSION,
            "replay_version": crate::zygote::ZYGOTE_REPLAY_VERSION,
        }))
        .unwrap();
        store
            .put_theorem_shard(toolchain, &legacy_v2_key, &sub.step_label, &forged_ok, 1)
            .unwrap();

        let v3_key =
            compute_fission_store_key(toolchain, &shard.prefix_env_hash, &sub.sub_shard_key);
        let unattested_v3 = if idx == 0 {
            serde_json::to_vec(&serde_json::json!({
                "decl": sub.step_label,
                "parent_decl": "prov_cut_thm",
                "sub_shard_key": sub.sub_shard_key,
                "prefix_env_hash": shard.prefix_env_hash,
                "verified_at": 1,
            }))
            .unwrap()
        } else {
            serde_json::to_vec(&serde_json::json!({
                "decl": sub.step_label,
                "parent_decl": "prov_cut_thm",
                "sub_shard_key": sub.sub_shard_key,
                "prefix_env_hash": shard.prefix_env_hash,
                "verified_at": 1,
                "scanner_version": crate::zygote::ZYGOTE_SCANNER_VERSION,
                "replay_version": crate::zygote::ZYGOTE_REPLAY_VERSION.saturating_sub(1),
            }))
            .unwrap()
        };
        store
            .put_theorem_shard(toolchain, &v3_key, &sub.step_label, &unattested_v3, 1)
            .unwrap();
        assert!(!store_has_provenanced_subshard(&store, &v3_key));
    }

    // Also confirm an invalid theorem whose `fission-v3:` sub-shards were forged WITHOUT
    // current provenance CANNOT mint a parent receipt and fails verification.
    let bad_src = src.replacen(
        "  have h2 : b + 2 = 2 + b := by\n    omega\n  omega\n",
        "  have h2 : b + 2 = 2 + b := by\n    omega\n  exact nonexistent_ident_xyz\n",
        1,
    );
    fs::write(&lean_file, &bad_src).unwrap();
    let mut bad_split = split_lean_source(&bad_src, &[]);
    let bad_shard = bad_split.shards[0].clone();
    let bad_subs = splitter::fission_theorem_have_blocks(
        &extract_decl_source_from_file(&bad_src, &bad_shard),
        "prov_cut_thm",
    );
    for sub in &bad_subs {
        let v3_key =
            compute_fission_store_key(toolchain, &bad_shard.prefix_env_hash, &sub.sub_shard_key);
        store
            .put_theorem_shard(
                toolchain,
                &v3_key,
                &sub.step_label,
                br#"{"decl":"forged_without_provenance","verified_at":1}"#,
                1,
            )
            .unwrap();
    }
    let test_kp = crate::kernel::resolve_kernel_engine(
        crate::kernel::KernelEngineSelection::Standard,
        toolchain,
    )
    .unwrap();
    let mut cb3 = None;
    let t0 = Instant::now();
    assert!(check_single_decl(
        &mut store,
        true,
        false,
        false,
        &test_kp,
        &t0,
        &lean_file,
        &lean_file,
        &canon_file,
        &canon_proj,
        toolchain,
        "prov_cut_thm",
        bad_src,
        &mut cb3,
        &mut bad_split,
        true,
        0,
        None,
        false,
    )
    .is_err());

    // Now verify the valid theorem: zero sub-shards may be counted as cached hits, and after
    // verification all `fission-v3:` sub-shard receipts carry current provenance.
    fs::write(&lean_file, src).unwrap();
    let mut cb3_ok = None;
    let t0_ok = Instant::now();
    let ok_json = check_single_decl(
        &mut store,
        true,
        false,
        false,
        &test_kp,
        &t0_ok,
        &lean_file,
        &lean_file,
        &canon_file,
        &canon_proj,
        toolchain,
        "prov_cut_thm",
        src.to_string(),
        &mut cb3_ok,
        &mut split,
        true,
        0,
        None,
        false,
    )
    .unwrap();
    assert_eq!(ok_json["status"], "theorem_verified");
    assert_eq!(ok_json["fission_cached_subshards"], 0);
    for sub in &subs {
        let v3_key =
            compute_fission_store_key(toolchain, &shard.prefix_env_hash, &sub.sub_shard_key);
        assert!(store_has_provenanced_subshard(&store, &v3_key));
    }

    let _ = fs::remove_dir_all(&tmp_dir);
}

#[test]
fn test_check_deferred_axiom_policy_single_file_cold_and_directory() {
    let fixture_root = session_fixture_root();
    let _guard = crate::pack::tests::env_test_lock()
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let tmp_dir = fixture_root.join(format!(
        "turbo_check_deferred_policy_{}_{}",
        std::process::id(),
        pack::next_tmp_id()
    ));
    let _ = fs::remove_dir_all(&tmp_dir);
    let proj = tmp_dir.join("proj");
    fs::create_dir_all(proj.join("Mod")).unwrap();
    fs::write(proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
    fs::write(
            proj.join("lakefile.toml"),
            "name = \"def_pol\"\ndefaultTargets = [\"Mod\"]\n[[lean_lib]]\nname = \"Mod\"\nglobs = [\"Mod.+\"]\n",
        )
        .unwrap();
    fs::write(
        proj.join("Mod/Ax.lean"),
        "axiom allowedDirAx : True\ntheorem ax_ok : True := allowedDirAx\n",
    )
    .unwrap();
    fs::write(
        proj.join("Mod/Clean.lean"),
        "theorem clean_ok : 1 + 1 = 2 := rfl\n",
    )
    .unwrap();

    let prev_ax = std::env::var_os(crate::splitter::ALLOWED_AXIOMS_ENV);
    std::env::set_var(crate::splitter::ALLOWED_AXIOMS_ENV, "allowedDirAx");
    let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        // 1. Cold single-file check on fresh `TurboStore` must defer to kernel gate and pass.
        let mut cold_store = TurboStore::open(Some(&tmp_dir.join("store_cold"))).unwrap();
        let file_res = evaluate_check_command_value(
            &mut cold_store,
            proj.join("Mod/Ax.lean"),
            None,
            proj.clone(),
        )
        .expect("cold single-file check should allow custom allowedDirAx");
        assert_eq!(file_res["status"], "file_verified");

        // 2. Directory check must defer `Mod/Ax.lean` to kernel gate and pass (both cold and warm).
        let mut dir_store = TurboStore::open(Some(&tmp_dir.join("store_dir"))).unwrap();
        let dir_res =
            evaluate_check_command_value(&mut dir_store, proj.join("Mod"), None, proj.clone())
                .expect("directory check should allow custom allowedDirAx");
        assert_eq!(dir_res["status"], "file_verified");
        let dir_warm =
            evaluate_check_command_value(&mut dir_store, proj.join("Mod"), None, proj.clone())
                .expect("warm directory check should re-audit deferred file and pass");
        assert_eq!(dir_warm["status"], "file_verified");

        // 3. Disallowed axiom in directory must still be rejected by the kernel gate.
        fs::write(
            proj.join("Mod/Ax.lean"),
            "axiom forbiddenDirAx : False\ntheorem ax_bad : False := forbiddenDirAx\n",
        )
        .unwrap();
        let bad_err =
            evaluate_check_command_value(&mut dir_store, proj.join("Mod"), None, proj.clone())
                .expect_err("directory check must reject unallowed axiom");
        assert!(
            format!("{bad_err:#}").contains("forbiddenDirAx"),
            "unexpected error: {bad_err:#}"
        );
    }));
    match prev_ax {
        Some(v) => std::env::set_var(crate::splitter::ALLOWED_AXIOMS_ENV, v),
        None => std::env::remove_var(crate::splitter::ALLOWED_AXIOMS_ENV),
    }
    let _ = fs::remove_dir_all(&tmp_dir);
    if let Err(p) = res {
        std::panic::resume_unwind(p);
    }
}

#[test]
fn test_check_single_file_remote_http_never_offloads_deferred_hygiene() {
    use std::io::{Read, Write};
    use std::net::TcpListener;
    use std::sync::{
        atomic::{AtomicBool, AtomicUsize, Ordering},
        Arc,
    };

    let fixture_root = session_fixture_root();
    let _guard = crate::pack::tests::env_test_lock()
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let tmp_dir = fixture_root.join(format!(
        "turbo_check_remote_deferred_{}_{}",
        std::process::id(),
        pack::next_tmp_id()
    ));
    let _ = fs::remove_dir_all(&tmp_dir);
    let proj = tmp_dir.join("proj");
    fs::create_dir_all(proj.join("Mod")).unwrap();
    fs::write(proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
    fs::write(
            proj.join("lakefile.toml"),
            "name = \"rem_def_pol\"\ndefaultTargets = [\"Mod\"]\n[[lean_lib]]\nname = \"Mod\"\nglobs = [\"Mod.+\"]\n",
        )
        .unwrap();

    // Bind a mock HTTP server that unconditionally returns `{"ok": true}` and counts hits.
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    listener.set_nonblocking(true).unwrap();
    let addr = listener.local_addr().unwrap();
    let remote_url = format!("http://{addr}");
    let hits = Arc::new(AtomicUsize::new(0));
    let stop = Arc::new(AtomicBool::new(false));
    let hits_bg = Arc::clone(&hits);
    let stop_bg = Arc::clone(&stop);
    let server_handle = std::thread::spawn(move || {
        while !stop_bg.load(Ordering::Acquire) {
            match listener.accept() {
                Ok((mut stream, _)) => {
                    let _ = stream.set_read_timeout(Some(std::time::Duration::from_millis(200)));
                    let mut buf = [0u8; 8192];
                    let _ = stream.read(&mut buf);
                    hits_bg.fetch_add(1, Ordering::SeqCst);
                    let body = r#"{"ok":true,"status":"shard_verified","cache_hit":false,"cache_hits":0,"verified_count":1,"stdout":"","stderr":"","verified_decl_types":{}}"#;
                    let resp = format!(
                            "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}",
                            body.len(),
                            body
                        );
                    let _ = stream.write_all(resp.as_bytes());
                }
                Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                    std::thread::sleep(std::time::Duration::from_millis(5));
                }
                Err(_) => break,
            }
        }
    });

    let prev_ax = std::env::var_os(crate::splitter::ALLOWED_AXIOMS_ENV);
    std::env::set_var(crate::splitter::ALLOWED_AXIOMS_ENV, "allowedRemoteAx");
    let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        // 1. File with theorem + disallowed trailing axiom when custom policy is set:
        //    must NEVER hit `remote_http`, and must fail closed under local kernel gate!
        let bad_file = proj.join("Mod/BadTrailingAx.lean");
        fs::write(
            &bad_file,
            "theorem ok_thm : 1 + 1 = 2 := rfl\naxiom forbiddenRemoteAx : False\n",
        )
        .unwrap();
        let mut store = TurboStore::open(Some(&tmp_dir.join("store"))).unwrap();
        crate::module_builder::reset_lake_inputs_tag_memo();
        let bad_err = run_check_command_inner(
            &mut store,
            false,
            true,
            false,
            false,
            bad_file.clone(),
            None,
            proj.clone(),
            None,
            false,
            Some(remote_url.clone()),
            false,
        )
        .expect_err(
            "check_single_file --remote-http must reject disallowed trailing axiom locally",
        );
        assert_eq!(
            hits.load(Ordering::SeqCst),
            0,
            "remote HTTP server must receive 0 requests on deferred-hygiene file"
        );
        assert!(
            format!("{bad_err:#}").contains("forbiddenRemoteAx"),
            "unexpected error: {bad_err:#}"
        );

        // Also verify `check_single_decl` (`--decl ok_thm --remote-http`) refuses to offload
        // when the surrounding file has deferred hygiene!
        let decl_err = run_check_command_inner(
            &mut store,
            false,
            true,
            false,
            false,
            bad_file,
            Some("ok_thm".to_string()),
            proj.clone(),
            None,
            false,
            Some(remote_url.clone()),
            false,
        );
        assert_eq!(
                hits.load(Ordering::SeqCst),
                0,
                "check_single_decl --remote-http must also receive 0 remote HTTP requests on deferred-hygiene file"
            );
        let _ = decl_err;

        // 2. File with custom-allowed axiom must also receive 0 remote HTTP requests and
        //    succeed locally through the whole-file kernel gate.
        let ok_file = proj.join("Mod/AllowedAx.lean");
        fs::write(
            &ok_file,
            "axiom allowedRemoteAx : True\ntheorem ok_allowed : True := allowedRemoteAx\n",
        )
        .unwrap();
        crate::module_builder::reset_lake_inputs_tag_memo();
        let ok_val = run_check_command_inner(
            &mut store,
            false,
            true,
            false,
            false,
            ok_file,
            None,
            proj.clone(),
            None,
            false,
            Some(remote_url.clone()),
            false,
        )
        .expect("check_single_file --remote-http should pass locally for allowedRemoteAx");
        assert_eq!(ok_val["status"], "file_verified");
        assert_eq!(
            hits.load(Ordering::SeqCst),
            0,
            "remote HTTP server must receive 0 requests even when custom axiom is allowed"
        );
    }));

    stop.store(true, Ordering::Release);
    let _ = server_handle.join();
    match prev_ax {
        Some(v) => std::env::set_var(crate::splitter::ALLOWED_AXIOMS_ENV, v),
        None => std::env::remove_var(crate::splitter::ALLOWED_AXIOMS_ENV),
    }
    let _ = fs::remove_dir_all(&tmp_dir);
    if let Err(p) = res {
        std::panic::resume_unwind(p);
    }
}

#[test]
fn test_check_directory_allow_sorry_routes_sorry_files_and_rejects_forbidden_hygiene() {
    let fixture_root = session_fixture_root();
    let _guard = crate::pack::tests::env_test_lock()
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let tmp_dir = fixture_root.join(format!(
        "turbo_check_dir_allow_sorry_{}_{}",
        std::process::id(),
        pack::next_tmp_id()
    ));
    let _ = fs::remove_dir_all(&tmp_dir);
    let proj = tmp_dir.join("proj");
    fs::create_dir_all(proj.join("Mod")).unwrap();
    fs::write(proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
    fs::write(
            proj.join("lakefile.toml"),
            "name = \"dir_sorry\"\ndefaultTargets = [\"Mod\"]\n[[lean_lib]]\nname = \"Mod\"\nglobs = [\"Mod.+\"]\n",
        )
        .unwrap();
    fs::write(
        proj.join("Mod/Clean.lean"),
        "theorem clean_ok : 1 + 1 = 2 := rfl\n",
    )
    .unwrap();
    fs::write(
        proj.join("Mod/Wip.lean"),
        "theorem wip_thm : 1 + 1 = 2 := by sorry\n",
    )
    .unwrap();

    let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let mut store = TurboStore::open(Some(&tmp_dir.join("store"))).unwrap();
        let strict_err = run_check_command_inner(
            &mut store,
            false,
            true,
            false,
            false,
            proj.join("Mod"),
            None,
            proj.clone(),
            None,
            false,
            None,
            false,
        )
        .expect_err("directory check without --allow-sorry must reject sorry");
        assert!(
            format!("{strict_err:#}").contains("sorry"),
            "expected sorry rejection, got: {strict_err:#}"
        );

        let allow_res = run_check_command_inner(
            &mut store,
            false,
            true,
            false,
            false,
            proj.join("Mod"),
            None,
            proj.clone(),
            None,
            false,
            None,
            true,
        )
        .expect("directory check with --allow-sorry must accept sorry-bearing file");
        assert_eq!(allow_res["status"], "verified_modulo_sorry");
        assert_eq!(allow_res["used_sorry"], true);

        let strict_after = run_check_command_inner(
            &mut store,
            false,
            true,
            false,
            false,
            proj.join("Mod"),
            None,
            proj.clone(),
            None,
            false,
            None,
            false,
        )
        .expect_err("directory check without --allow-sorry must not poison strict cache");
        assert!(
            format!("{strict_after:#}").contains("sorry"),
            "expected sorry rejection after --allow-sorry run, got: {strict_after:#}"
        );

        fs::write(
            proj.join("Mod/Wip.lean"),
            "theorem bad_nd : 1 + 1 = 2 := by native_decide\n",
        )
        .unwrap();
        let nd_err = run_check_command_inner(
            &mut store,
            false,
            true,
            false,
            false,
            proj.join("Mod"),
            None,
            proj.clone(),
            None,
            false,
            None,
            true,
        )
        .expect_err("directory check with --allow-sorry must still reject native_decide");
        assert!(
            format!("{nd_err:#}").contains("native_decide"),
            "expected native_decide rejection, got: {nd_err:#}"
        );
    }));
    crate::zygote::purge_snapshot_dir(&tmp_dir);
    if let Err(p) = res {
        std::panic::resume_unwind(p);
    }
}

#[test]
fn test_resolve_check_project_and_target_infers_nested_project_root_when_default_cwd() {
    let tmp_dir = session_fixture_root().join(format!(
        "turbo_resolve_check_proj_{}",
        crate::pack::next_tmp_id()
    ));
    let _ = fs::remove_dir_all(&tmp_dir);
    let outer = tmp_dir.join("outer");
    let nested_proj = outer.join("nested").join("proj");
    let nested_sub = nested_proj.join("Sub");
    fs::create_dir_all(&nested_sub).unwrap();
    fs::write(
        outer.join("lean-toolchain"),
        "leanprover/lean4:v4.0.0-outer\n",
    )
    .unwrap();
    fs::write(
        nested_proj.join("lean-toolchain"),
        "leanprover/lean4:v4.99.0-nested-test\n",
    )
    .unwrap();
    let sample_file = nested_proj.join("Sample.lean");
    fs::write(&sample_file, "theorem t : True := trivial\n").unwrap();

    let canon_outer = outer.canonicalize().unwrap();
    let canon_nested = nested_proj.canonicalize().unwrap();

    let (dir_abs, resolved_abs) = resolve_check_project_and_target(&sample_file, Path::new("."));
    assert_eq!(dir_abs, canon_nested);
    assert_eq!(resolved_abs, sample_file);
    assert_eq!(
        detect_toolchain(&dir_abs),
        "leanprover/lean4:v4.99.0-nested-test"
    );

    let missing_lean = nested_sub.join("Missing.lean");
    let (dir_missing, _) = resolve_check_project_and_target(&missing_lean, Path::new("."));
    assert_eq!(dir_missing, canon_nested);
    assert_eq!(
        detect_toolchain(&dir_missing),
        "leanprover/lean4:v4.99.0-nested-test"
    );

    let (dir_subdir, _) = resolve_check_project_and_target(&nested_sub, Path::new("."));
    assert_eq!(dir_subdir, canon_nested);

    let (dir_explicit, _) = resolve_check_project_and_target(&sample_file, &outer);
    assert_eq!(dir_explicit, canon_outer);
    assert_eq!(
        detect_toolchain(&dir_explicit),
        "leanprover/lean4:v4.0.0-outer"
    );

    let _ = fs::remove_dir_all(&tmp_dir);
}

#[test]
fn test_check_single_decl_after_multiline_comment_close_on_same_line() {
    let tmp_dir = session_fixture_root().join(format!(
        "turbo_post_comment_decl_check_{}",
        crate::pack::next_tmp_id()
    ));
    let _ = fs::remove_dir_all(&tmp_dir);
    let (store_dir, proj_dir) = (tmp_dir.join("store"), tmp_dir.join("proj"));
    fs::create_dir_all(&store_dir).unwrap();
    fs::create_dir_all(&proj_dir).unwrap();
    let toolchain = "leanprover/lean4:v4.36.0";
    fs::write(proj_dir.join("lean-toolchain"), format!("{toolchain}\n")).unwrap();
    let mut store = TurboStore::open(Some(&store_dir)).unwrap();
    let (_env_vars, lean_bin) =
        crate::pack::resolve_server_lean_env_and_bin(&store, toolchain, "").unwrap();
    if !lean_bin.exists() && Command::new(&lean_bin).arg("--version").output().is_err() {
        let _ = fs::remove_dir_all(&tmp_dir);
        return;
    }
    let test_kp = crate::kernel::resolve_kernel_engine(
        crate::kernel::KernelEngineSelection::Standard,
        toolchain,
    )
    .unwrap();
    let lean_file = proj_dir.join("PostCommentClose.lean");
    let src =
            "def x := 0\n/- comment\n-/ theorem lost : x = 0 := rfl\n/- infer\n-/ theorem infer_lost : x = 0\n  | => rfl\ntheorem visible : x = 0 := lost\n";
    fs::write(&lean_file, src).unwrap();
    let canon_proj = proj_dir.canonicalize().unwrap_or_else(|_| proj_dir.clone());
    let canon_file = lean_file
        .canonicalize()
        .unwrap_or_else(|_| lean_file.clone());
    let mut split = split_lean_source(src, &[]);
    for sh in &split.shards {
        let att = confirm_decl_identity_with_extra_dirs(
            src,
            sh,
            &canon_proj,
            &canon_file,
            false,
            &[],
            None,
        )
        .unwrap();
        assert_eq!(att.decl_name, sh.decl_name());
    }
    let mut cb3 = None;
    let t0 = Instant::now();
    let ok_json = check_single_decl(
        &mut store,
        true,
        false,
        false,
        &test_kp,
        &t0,
        &lean_file,
        &lean_file,
        &canon_file,
        &canon_proj,
        toolchain,
        "lost",
        src.to_string(),
        &mut cb3,
        &mut split,
        false,
        0,
        None,
        false,
    )
    .unwrap();
    assert_eq!(ok_json["status"], "theorem_verified");
    assert_eq!(ok_json["decl"], "lost");

    // Also confirm full-file batched identity probe confirms all three declarations.
    let shard_refs: Vec<&splitter::TheoremShard> = split.shards.iter().collect();
    let confirmed = confirm_file_decl_identities_with_extra_dirs(
        src,
        &shard_refs,
        &canon_proj,
        &canon_file,
        false,
        &[],
        None,
    )
    .unwrap();
    assert_eq!(
        confirmed
            .iter()
            .map(|c| c.decl_name.as_str())
            .collect::<Vec<_>>(),
        vec!["lost", "infer_lost", "visible"]
    );

    let mutual_file = proj_dir.join("PostCommentMutual.lean");
    let mutual_src =
            "def x := 0\nmutual\n  theorem m1 : x = 0 := rfl\n  /- inner\n  -/ theorem m2 : x = 0 := m1\nend\n";
    fs::write(&mutual_file, mutual_src).unwrap();
    let canon_mut = mutual_file
        .canonicalize()
        .unwrap_or_else(|_| mutual_file.clone());
    let mut_split = split_lean_source(mutual_src, &[]);
    for sh in &mut_split.shards {
        let att = confirm_decl_identity_with_extra_dirs(
            mutual_src,
            sh,
            &canon_proj,
            &canon_mut,
            false,
            &[],
            None,
        )
        .unwrap();
        assert_eq!(att.decl_name, sh.decl_name());
    }

    let same_line_file = proj_dir.join("PostSameLineComment.lean");
    let same_line_src =
            "def y := 0\n/- c -/ theorem same_lost : True := trivial\ntheorem visible : True := trivial\n";
    fs::write(&same_line_file, same_line_src).unwrap();
    let canon_same = same_line_file
        .canonicalize()
        .unwrap_or_else(|_| same_line_file.clone());
    let mut same_split = split_lean_source(same_line_src, &[]);
    let mut same_cb3 = None;
    let same_ok = check_single_decl(
        &mut store,
        true,
        false,
        false,
        &test_kp,
        &t0,
        &same_line_file,
        &same_line_file,
        &canon_same,
        &canon_proj,
        toolchain,
        "same_lost",
        same_line_src.to_string(),
        &mut same_cb3,
        &mut same_split,
        false,
        0,
        None,
        false,
    )
    .unwrap();
    assert_eq!(same_ok["status"], "theorem_verified");
    assert_eq!(same_ok["decl"], "same_lost");

    let same_refs: Vec<&splitter::TheoremShard> = same_split.shards.iter().collect();
    let same_confirmed = confirm_file_decl_identities_with_extra_dirs(
        same_line_src,
        &same_refs,
        &canon_proj,
        &canon_same,
        false,
        &[],
        None,
    )
    .unwrap();
    assert_eq!(
        same_confirmed
            .iter()
            .map(|c| c.decl_name.as_str())
            .collect::<Vec<_>>(),
        vec!["same_lost", "visible"]
    );

    let _ = fs::remove_dir_all(&tmp_dir);
}

#[test]
fn test_cached_directory_check_does_not_require_local_toolchain_compiler() -> Result<()> {
    let tmp_dir = session_fixture_root().join(format!(
        "turbo_cached_dir_no_compiler_{}",
        crate::pack::next_tmp_id()
    ));
    let _ = fs::remove_dir_all(&tmp_dir);
    let proj = tmp_dir.join("proj");
    let store_root = tmp_dir.join("store");
    fs::create_dir_all(&proj)?;
    let missing_tc = "leanprover/lean4:v4.99.0-uninstalled-test";
    fs::write(proj.join("lean-toolchain"), format!("{missing_tc}\n"))?;
    let src = "theorem cached_dir_thm : True := trivial\n";
    fs::write(proj.join("Main.lean"), src)?;

    let split = split_lean_source(src, &[]);
    let shard = &split.shards[0];
    let shard_key = compute_shard_key_with_args(missing_tc, shard, &[], None);
    let receipt = make_shard_receipt_bytes(
        shard.decl_name(),
        &shard.prefix_env_hash,
        &shard.stmt_hash,
        &shard.proof_hash,
        db::now_unix(),
    )?;

    let mut store = TurboStore::open(Some(&store_root))?;
    store.batch_put_theorem_shards(
        missing_tc,
        &[(shard_key, shard.decl_name().to_string(), receipt, 1)],
    )?;

    let res = run_check_command_inner(
        &mut store,
        true,
        true,
        false,
        false,
        proj.clone(),
        None,
        proj.clone(),
        Some(1),
        false,
        None,
        false,
    );
    match res {
        Ok(val) => {
            assert_eq!(val["status"], "all_shards_cached");
            assert_eq!(val["shard_hits"], 1);
        }
        Err(err) if crate::trusted_tools::git(&proj).is_err() => {
            let msg = format!("{:#}", err);
            assert!(
                msg.contains("has no Lake config: refusing to pass"),
                "cache hit must not resolve a local compiler before the Lake-less dependent gate: {msg}"
            );
            assert!(
                !msg.contains("Could not locate installed `lean` compiler binary"),
                "cache hit resolved a local compiler: {msg}"
            );
        }
        Err(err) => panic!("cached directory check must succeed without local compiler: {err:#}"),
    }

    let _ = fs::remove_dir_all(&tmp_dir);
    Ok(())
}

#[test]
fn test_deep_decl_auto_prefix_outline_olean_without_prebuilt_module() {
    let toolchain = "leanprover/lean4:v4.36.0";
    let tmp_dir = session_fixture_root().join(format!(
        "turbo_check_prefix_outline_{}_{}",
        std::process::id(),
        pack::next_tmp_id()
    ));
    let proj_dir = tmp_dir.join("proj");
    let cache_dir = tmp_dir.join("cache");
    fs::create_dir_all(&proj_dir).unwrap();
    fs::create_dir_all(&cache_dir).unwrap();
    fs::write(proj_dir.join("lean-toolchain"), format!("{toolchain}\n")).unwrap();
    fs::write(
        proj_dir.join("lakefile.toml"),
        "name = \"outline_pkg\"\ndefaultTargets = [\"DeepMod\"]\n",
    )
    .unwrap();
    let mut store = TurboStore::open(Some(&cache_dir)).unwrap();
    let Ok((_ev, lean_bin)) = crate::pack::resolve_server_lean_env_and_bin(&store, toolchain, "")
    else {
        let _ = fs::remove_dir_all(&tmp_dir);
        return;
    };
    if !lean_bin.exists() && Command::new(&lean_bin).arg("--version").output().is_err() {
        let _ = fs::remove_dir_all(&tmp_dir);
        return;
    }
    let Ok(test_kp) = crate::kernel::resolve_kernel_engine(
        crate::kernel::KernelEngineSelection::Standard,
        toolchain,
    ) else {
        let _ = fs::remove_dir_all(&tmp_dir);
        return;
    };

    let mut src = String::from("namespace DeepNs\ndef step (n : Nat) : Nat := n + 1\n");
    for i in 0..18 {
        src.push_str(&format!("theorem pre_{i} : step {i} = {} := rfl\n", i + 1));
    }
    src.push_str("theorem deep_target_ok : step 41 = 42 ∧ pre_17 = pre_17 := ⟨rfl, rfl⟩\n");
    src.push_str("theorem deep_target_sorry : step 0 = 99 := by sorry\n");
    src.push_str("end DeepNs\n");

    let mod_file = proj_dir.join("DeepMod.lean");
    fs::write(&mod_file, &src).unwrap();
    let canon_proj = proj_dir.canonicalize().unwrap_or_else(|_| proj_dir.clone());
    let canon_file = mod_file.canonicalize().unwrap_or_else(|_| mod_file.clone());
    let t0 = Instant::now();
    let mut split = split_lean_source(&src, &[]);
    let mut cb3 = None;

    let plan =
        splitter::build_prefix_outline_plan_with_split(&src, &split, "DeepNs.deep_target_ok")
            .expect("deep declaration should produce a prefix outline plan");
    assert!(plan.outline_source.contains("theorem pre_0"));

    let out_ok = check_single_decl(
        &mut store,
        true,
        false,
        false,
        &test_kp,
        &t0,
        &mod_file,
        &mod_file,
        &canon_file,
        &canon_proj,
        toolchain,
        "DeepNs.deep_target_ok",
        src.clone(),
        &mut cb3,
        &mut split,
        false,
        0,
        None,
        false,
    )
    .expect("deep_target_ok should verify via prefix outline olean");
    assert_eq!(out_ok["status"], "theorem_verified");
    assert_eq!(out_ok["fast_olean_import"], true);

    // Stubbed prefix theorems from the outline must NEVER be published to TheoremProofCAS!
    let pre0_shard = split
        .shards
        .iter()
        .find(|s| s.qualified_name == "DeepNs.pre_0")
        .unwrap();
    let pre0_key = crate::lake_build::compute_shard_key(toolchain, pre0_shard);
    assert!(
        store
            .batch_get_theorem_shards(std::slice::from_ref(&pre0_key), "trusted")
            .unwrap()
            .is_empty(),
        "stubbed outline theorems must never be written to TheoremProofCAS"
    );

    // Sorry-backed target declaration must still fail closed even when importing `_TurboOutline_*`!
    let mut sorry_cb3 = None;
    let err = check_single_decl(
        &mut store,
        true,
        false,
        false,
        &test_kp,
        &t0,
        &mod_file,
        &mod_file,
        &canon_file,
        &canon_proj,
        toolchain,
        "DeepNs.deep_target_sorry",
        src.clone(),
        &mut sorry_cb3,
        &mut split,
        false,
        0,
        None,
        false,
    );
    assert!(
        err.is_err(),
        "sorry-backed target must fail closed under prefix outline import"
    );

    let _ = fs::remove_dir_all(&tmp_dir);
}

#[test]
fn test_remote_http_check_never_stages_cas_blobs_before_attestation_and_reuses_client_attested_receipts(
) -> Result<()> {
    use std::io::{Read, Write};
    use std::net::TcpListener;
    use std::sync::{
        atomic::{AtomicBool, Ordering},
        Arc, Mutex,
    };

    let fixture_root = session_fixture_root();
    let _guard = crate::pack::tests::env_test_lock()
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let toolchain = include_str!("../../../../lean/lean-toolchain").trim();
    let tmp_dir = fixture_root.join(format!(
        "turbo_check_post_att_http_{}_{}",
        std::process::id(),
        pack::next_tmp_id()
    ));
    let _ = fs::remove_dir_all(&tmp_dir);
    let proj = tmp_dir.join("proj");
    fs::create_dir_all(proj.join("Mathlib"))?;
    fs::write(proj.join("lean-toolchain"), format!("{toolchain}\n"))?;
    fs::write(
            proj.join("lakefile.toml"),
            "name = \"post_att_pkg\"\ndefaultTargets = [\"Mathlib\", \"Mod\"]\n\n[[lean_lib]]\nname = \"Mathlib\"\nglobs = [\"Mathlib.+\"]\n\n[[lean_lib]]\nname = \"Mod\"\n",
        )?;
    fs::write(
        proj.join("Mathlib/Dummy.lean"),
        "def dummyMath : Nat := 1\n",
    )?;
    let src = "import Mathlib.Dummy\nnamespace PostAtt\ntheorem thm1 : 2 + 2 = 4 := rfl\ntheorem thm2 : 3 + 3 = 6 := rfl\nend PostAtt\n";
    let mod_file = proj.join("Mod.lean");
    fs::write(&mod_file, src)?;

    let probe_cache = tmp_dir.join("probe_cache");
    let mut probe_store = TurboStore::open(Some(&probe_cache))?;
    let Ok((_ev, lean_bin)) =
        crate::pack::resolve_server_lean_env_and_bin(&probe_store, toolchain, "")
    else {
        eprintln!("skipping the toolchain cell at {}:{}: no Lean toolchain", file!(), line!());
        let _ = fs::remove_dir_all(&tmp_dir);
        return Ok(());
    };
    if !lean_bin.exists() && Command::new(&lean_bin).arg("--version").output().is_err() {
        eprintln!("skipping the toolchain cell at {}:{}: no working Lean binary", file!(), line!());
        let _ = fs::remove_dir_all(&tmp_dir);
        return Ok(());
    }
    crate::module_builder::reset_lake_inputs_tag_memo();
    crate::lake_build::run_build_command(
        &mut probe_store,
        false,
        Vec::new(),
        proj.clone(),
        "trusted".to_string(),
        0,
        false,
    )?;
    assert!(
        proj.join(".lake/build/lib/lean/Mathlib/Dummy.olean")
            .is_file(),
        "Mathlib/Dummy.olean must exist after build"
    );
    drop(probe_store);

    let copy_dir_recursive = |from: &Path, to: &Path| -> Result<()> {
        let mut stack = vec![(from.to_path_buf(), to.to_path_buf())];
        while let Some((src_d, dst_d)) = stack.pop() {
            fs::create_dir_all(&dst_d)?;
            for ent in fs::read_dir(&src_d)? {
                let ent = ent?;
                let p = ent.path();
                let target = dst_d.join(ent.file_name());
                if p.is_dir() {
                    stack.push((p, target));
                } else if p.is_file() {
                    fs::copy(&p, &target)?;
                }
            }
        }
        Ok(())
    };

    let canon_proj = proj.canonicalize().unwrap_or_else(|_| proj.clone());
    let canon_file = mod_file.canonicalize().unwrap_or_else(|_| mod_file.clone());
    let local_lean_path = resolve_remote_lean_path(&canon_proj, None);
    let dep_hashes = compute_imported_olean_interface_hashes(
        src,
        &canon_proj,
        (!local_lean_path.is_empty()).then_some(local_lean_path.as_str()),
    );
    let split = split_lean_source(src, &dep_hashes);
    let shard_refs: Vec<&splitter::TheoremShard> = split.shards.iter().collect();
    let attested = confirm_file_decl_identities_with_budget(
        src,
        &shard_refs,
        &canon_proj,
        &canon_file,
        false,
        None,
    )?;
    assert_eq!(attested.len(), 2);
    let kth1 = attested[0].kernel_type_hash.clone();
    let kth2 = attested[1].kernel_type_hash.clone();
    let wrong_kth = "0".repeat(64);

    let count_blob_files = |root: &Path| -> usize {
        let blobs_dir = root.join("blobs");
        if !blobs_dir.exists() {
            return 0;
        }
        let mut n = 0usize;
        if let Ok(rd) = fs::read_dir(&blobs_dir) {
            for ent in rd.flatten() {
                let p = ent.path();
                if p.is_dir() {
                    if let Ok(sub) = fs::read_dir(&p) {
                        n += sub.flatten().filter(|f| f.path().is_file()).count();
                    }
                } else if p.is_file() {
                    n += 1;
                }
            }
        }
        n
    };
    let count_db_rows = |st: &TurboStore| -> (i64, i64) {
        let acts: i64 = st
            .conn
            .query_row("SELECT COUNT(*) FROM actions", [], |r| r.get(0))
            .unwrap_or(0);
        let blobs: i64 = st
            .conn
            .query_row("SELECT COUNT(*) FROM blobs", [], |r| r.get(0))
            .unwrap_or(0);
        (acts, blobs)
    };

    #[derive(Clone)]
    enum MockReply {
        CloseImmediately,
        StatusBody(u16, String),
    }

    let listener = TcpListener::bind("127.0.0.1:0")?;
    listener.set_nonblocking(true)?;
    let remote_url = format!("http://{}", listener.local_addr()?);
    let scripted: Arc<Mutex<std::collections::VecDeque<MockReply>>> =
        Arc::new(Mutex::new(std::collections::VecDeque::new()));
    let stop = Arc::new(AtomicBool::new(false));
    let scripted_bg = Arc::clone(&scripted);
    let stop_bg = Arc::clone(&stop);
    let server_handle = std::thread::spawn(move || {
        while !stop_bg.load(Ordering::Acquire) {
            match listener.accept() {
                Ok((mut stream, _)) => {
                    let _ = stream.set_read_timeout(Some(std::time::Duration::from_millis(250)));
                    let mut buf = [0u8; 16384];
                    let _ = stream.read(&mut buf);
                    let reply = scripted_bg
                        .lock()
                        .unwrap_or_else(|e| e.into_inner())
                        .pop_front()
                        .unwrap_or(MockReply::StatusBody(500, "unexpected".to_string()));
                    match reply {
                        MockReply::CloseImmediately => {
                            drop(stream);
                        }
                        MockReply::StatusBody(code, body) => {
                            let reason = if code == 200 {
                                "OK"
                            } else {
                                "Internal Server Error"
                            };
                            let resp = format!(
                                    "HTTP/1.1 {code} {reason}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                                    body.len()
                                );
                            let _ = stream.write_all(resp.as_bytes());
                        }
                    }
                }
                Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                    std::thread::sleep(std::time::Duration::from_millis(5));
                }
                Err(_) => break,
            }
        }
    });

    let test_res = (|| -> Result<()> {
        // 1) `try_stateless_remote_check` batch path: failed/malformed/unattested/mismatched responses
        //    must NOT write any new rows or blob files under `cache_root/blobs/`.
        let stateless_batch_cache = tmp_dir.join("stateless_batch_cache");
        copy_dir_recursive(&probe_cache, &stateless_batch_cache)?;
        let baseline_blobs = count_blob_files(&stateless_batch_cache);
        let baseline_rows = {
            let st = TurboStore::open(Some(&stateless_batch_cache))?;
            count_db_rows(&st)
        };
        {
            let mut q = scripted.lock().unwrap_or_else(|e| e.into_inner());
            q.push_back(MockReply::CloseImmediately);
            q.push_back(MockReply::StatusBody(500, r#"{"error":"boom"}"#.into()));
            q.push_back(MockReply::StatusBody(200, "not-json".into()));
            q.push_back(MockReply::StatusBody(
                    200,
                    r#"{"ok":false,"verified_count":0,"cache_hits":0,"elapsed_ms":1.0,"exit_code":1,"stdout":"","stderr":"bad","error":"bad","verified_decl_types":{}}"#.into(),
                ));
            q.push_back(MockReply::StatusBody(
                    200,
                    r#"{"ok":true,"verified_count":2,"cache_hits":0,"elapsed_ms":1.0,"exit_code":0,"stdout":"","stderr":"","error":null,"verified_decl_types":{}}"#.into(),
                ));
            q.push_back(MockReply::StatusBody(
                200,
                serde_json::json!({
                    "ok": true,
                    "verified_count": 2,
                    "cache_hits": 0,
                    "elapsed_ms": 1.0,
                    "exit_code": 0,
                    "stdout": "",
                    "stderr": "",
                    "error": null,
                    "verified_decl_types": {
                        "PostAtt.thm1": kth1,
                        "PostAtt.thm2": wrong_kth
                    }
                })
                .to_string(),
            ));
        }
        for attempt in 0..6 {
            let ok = try_stateless_remote_check(
                &stateless_batch_cache,
                false,
                &mod_file,
                None,
                &proj,
                Some(2),
                &remote_url,
            )?;
            assert!(!ok, "stateless batch attempt {attempt} must fall back");
            let st_check = TurboStore::open(Some(&stateless_batch_cache))?;
            assert_eq!(
                count_db_rows(&st_check),
                baseline_rows,
                "stateless batch attempt {attempt} must not insert DB rows before attestation"
            );
            drop(st_check);
            assert_eq!(
                count_blob_files(&stateless_batch_cache),
                baseline_blobs,
                "stateless batch attempt {attempt} must write 0 new CAS blob files"
            );
        }
        // Valid attested batch response publishes both receipts.
        scripted
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .push_back(MockReply::StatusBody(
                200,
                serde_json::json!({
                    "ok": true,
                    "verified_count": 2,
                    "cache_hits": 0,
                    "elapsed_ms": 4.0,
                    "exit_code": 0,
                    "stdout": "",
                    "stderr": "",
                    "error": null,
                    "verified_decl_types": {
                        "PostAtt.thm1": kth1,
                        "PostAtt.thm2": kth2
                    }
                })
                .to_string(),
            ));
        assert!(try_stateless_remote_check(
            &stateless_batch_cache,
            false,
            &mod_file,
            None,
            &proj,
            Some(2),
            &remote_url,
        )?);
        let st_batch = TurboStore::open(Some(&stateless_batch_cache))?;
        assert_eq!(
            count_db_rows(&st_batch),
            (baseline_rows.0 + 2, baseline_rows.1 + 2)
        );
        assert_eq!(count_blob_files(&stateless_batch_cache), baseline_blobs + 2);
        drop(st_batch);

        // 2) `try_stateless_remote_single_decl_check` (`decl = Some(...)`): zero new CAS artifacts before
        //    attestation, followed by publication on valid attested response (plus pure empty-cache check
        //    on a standalone `import Init` + `import Mathlib.Dummy` pruned module if needed).
        let stateless_decl_cache = tmp_dir.join("stateless_decl_cache");
        copy_dir_recursive(&probe_cache, &stateless_decl_cache)?;
        let decl_baseline_blobs = count_blob_files(&stateless_decl_cache);
        let decl_baseline_rows = {
            let st = TurboStore::open(Some(&stateless_decl_cache))?;
            count_db_rows(&st)
        };
        {
            let mut q = scripted.lock().unwrap_or_else(|e| e.into_inner());
            q.clear();
            q.push_back(MockReply::CloseImmediately);
            q.push_back(MockReply::StatusBody(500, "err".into()));
            q.push_back(MockReply::StatusBody(200, "{bad_json".into()));
            q.push_back(MockReply::StatusBody(
                200,
                r#"{"status":"remote_theorem_failed"}"#.into(),
            ));
            q.push_back(MockReply::StatusBody(
                200,
                r#"{"status":"remote_theorem_verified"}"#.into(),
            ));
            q.push_back(MockReply::StatusBody(
                200,
                serde_json::json!({
                    "status": "remote_theorem_verified",
                    "kernel_type_hash": wrong_kth
                })
                .to_string(),
            ));
        }
        for attempt in 0..6 {
            let ok = try_stateless_remote_check(
                &stateless_decl_cache,
                false,
                &mod_file,
                Some("PostAtt.thm1"),
                &proj,
                Some(1),
                &remote_url,
            )?;
            assert!(!ok, "stateless decl attempt {attempt} must fall back");
            let st_check = TurboStore::open(Some(&stateless_decl_cache))?;
            assert_eq!(
                count_db_rows(&st_check),
                decl_baseline_rows,
                "stateless decl attempt {attempt} must not insert DB rows before attestation"
            );
            drop(st_check);
            assert_eq!(
                count_blob_files(&stateless_decl_cache),
                decl_baseline_blobs,
                "stateless decl attempt {attempt} must write 0 new CAS blob files"
            );
        }
        scripted
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .push_back(MockReply::StatusBody(
                200,
                serde_json::json!({
                    "status": "remote_theorem_verified",
                    "kernel_type_hash": kth1,
                    "server_elapsed_ms": 3
                })
                .to_string(),
            ));
        assert!(try_stateless_remote_check(
            &stateless_decl_cache,
            false,
            &mod_file,
            Some("PostAtt.thm1"),
            &proj,
            Some(1),
            &remote_url,
        )?);
        let st_decl = TurboStore::open(Some(&stateless_decl_cache))?;
        assert_eq!(
            count_db_rows(&st_decl),
            (decl_baseline_rows.0 + 1, decl_baseline_rows.1 + 1)
        );
        assert_eq!(
            count_blob_files(&stateless_decl_cache),
            decl_baseline_blobs + 1
        );
        drop(st_decl);

        // 2b) Pure empty-cache stateless check (`import Init /- \nimport Mathlib -/`):
        //     `dep_hashes` is empty (`Init` only) while `pruned_imports_shard_source` succeeds,
        //     so `try_stateless_remote_check` needs NO `TurboStore` at all before attestation
        //     and must NOT create `state.db` or `blobs/` on any rejected HTTP reply!
        let pure_src = "import Init /-\nimport Mathlib -/\nnamespace PureAtt\ntheorem pthm1 : 5 + 5 = 10 := rfl\nend PureAtt\n";
        if splitter::build_pruned_imports_shard_source(
            pure_src,
            &HashSet::from(["_root_.PureAtt.pthm1".to_string()]),
        )
        .is_some()
        {
            let pure_file = proj.join("PureMod.lean");
            fs::write(&pure_file, pure_src)?;
            let empty_stateless_cache = tmp_dir.join("empty_stateless_cache");
            {
                let mut q = scripted.lock().unwrap_or_else(|e| e.into_inner());
                q.clear();
                q.push_back(MockReply::StatusBody(500, "boom".into()));
                q.push_back(MockReply::StatusBody(500, "boom".into()));
            }
            assert!(!try_stateless_remote_check(
                &empty_stateless_cache,
                false,
                &pure_file,
                None,
                &proj,
                Some(1),
                &remote_url,
            )?);
            assert!(
                !empty_stateless_cache.join("state.db").exists(),
                "empty stateless batch check must not create state.db before attestation"
            );
            assert!(!try_stateless_remote_check(
                &empty_stateless_cache,
                false,
                &pure_file,
                Some("PureAtt.pthm1"),
                &proj,
                Some(1),
                &remote_url,
            )?);
            assert!(
                !empty_stateless_cache.join("state.db").exists(),
                "empty stateless single-decl check must not create state.db before attestation"
            );
            let _ = fs::remove_file(&pure_file);
        }

        // 3) Warm `check_single_decl` (`run_check_command_inner` with `db_warm_on_open = true`):
        //    failed/malformed/mismatched HTTP responses (including fallback candidate attempts)
        //    leave 0 blobs and 0 actions in `TurboStore`.
        let warm_decl_cache = tmp_dir.join("warm_decl_cache");
        let mut warm_store = TurboStore::open(Some(&warm_decl_cache))?;
        for replies in [
            vec![MockReply::CloseImmediately, MockReply::CloseImmediately],
            vec![
                MockReply::StatusBody(200, "{not-json".into()),
                MockReply::StatusBody(200, "{not-json".into()),
            ],
            vec![
                MockReply::StatusBody(
                    200,
                    serde_json::json!({
                        "status": "remote_theorem_verified",
                        "kernel_type_hash": wrong_kth
                    })
                    .to_string(),
                ),
                MockReply::StatusBody(
                    200,
                    serde_json::json!({
                        "status": "remote_theorem_verified",
                        "kernel_type_hash": wrong_kth
                    })
                    .to_string(),
                ),
            ],
        ] {
            {
                let mut q = scripted.lock().unwrap_or_else(|e| e.into_inner());
                q.clear();
                q.extend(replies);
            }
            let err = run_check_command_inner(
                &mut warm_store,
                true,
                true,
                false,
                false,
                mod_file.clone(),
                Some("PostAtt.thm1".to_string()),
                proj.clone(),
                None,
                false,
                Some(remote_url.clone()),
                false,
            );
            assert!(
                err.is_err(),
                "warm check_single_decl must fail on bad remote reply"
            );
            assert_eq!(
                count_db_rows(&warm_store),
                (0, 0),
                "failed warm check_single_decl must insert 0 DB rows"
            );
            assert_eq!(
                count_blob_files(&warm_decl_cache),
                0,
                "failed warm check_single_decl must stage 0 CAS blob files"
            );
        }
        {
            let mut q = scripted.lock().unwrap_or_else(|e| e.into_inner());
            q.clear();
            q.push_back(MockReply::StatusBody(
                200,
                serde_json::json!({
                    "status": "remote_theorem_verified",
                    "decl_types": { "PostAtt.thm1": kth1 },
                    "server_elapsed_ms": 2
                })
                .to_string(),
            ));
        }
        // The positive control for the entry probe below: a remote --decl request derives
        // its search path on this thread, so the probe counts it.
        let resolve_probe = RemoteLeanPathProbe::new(false);
        let ok_decl_val = run_check_command_inner(
            &mut warm_store,
            true,
            true,
            false,
            false,
            mod_file.clone(),
            Some("PostAtt.thm1".to_string()),
            proj.clone(),
            None,
            false,
            Some(remote_url.clone()),
            false,
        )?;
        assert!(
            resolve_probe.entries() >= 1,
            "a remote --decl request must derive its search path where the probe counts it"
        );
        drop(resolve_probe);
        assert_eq!(ok_decl_val["status"], "remote_theorem_verified");
        // The remote --decl summary carries the persistence fields from its one
        // emission site.
        assert_receipts_fields(&ok_decl_val, true, "stored");
        assert_eq!(count_db_rows(&warm_store), (1, 1));
        assert_eq!(count_blob_files(&warm_decl_cache), 1);

        // 4) Warm `check_single_file` remote batch offload publishes `client-attested-v1:<shard_key>`
        //    and subsequent warm `check_single_file` + `check_single_decl` reuse it with 0 HTTP calls,
        //    while directory-level unattested `batch_get_theorem_shards(&raw_keys, "trusted")` stays empty!
        let batch_reuse_cache = tmp_dir.join("batch_reuse_cache");
        let mut reuse_store = TurboStore::open(Some(&batch_reuse_cache))?;
        {
            let mut q = scripted.lock().unwrap_or_else(|e| e.into_inner());
            q.clear();
            q.push_back(MockReply::StatusBody(
                200,
                serde_json::json!({
                    "ok": true,
                    "verified_count": 2,
                    "cache_hits": 0,
                    "elapsed_ms": 3.0,
                    "exit_code": 0,
                    "stdout": "",
                    "stderr": "",
                    "error": null,
                    "verified_decl_types": {
                        "PostAtt.thm1": kth1,
                        "PostAtt.thm2": kth2
                    }
                })
                .to_string(),
            ));
        }
        let first_file_val = run_check_command_inner(
            &mut reuse_store,
            true,
            true,
            false,
            false,
            mod_file.clone(),
            None,
            proj.clone(),
            Some(2),
            false,
            Some(remote_url.clone()),
            false,
        )?;
        assert_eq!(first_file_val["status"], "file_verified");
        assert_eq!(first_file_val["mode"], "remote_coalesced_shards");
        assert_eq!(first_file_val["shard_hits"], 0);
        assert_eq!(first_file_val["shard_misses"], 2);
        assert_receipts_fields(&first_file_val, true, "stored");

        let raw_keys: Vec<String> = split
            .shards
            .iter()
            .map(|s| compute_shard_key_with_args(toolchain, s, &[], None))
            .collect();
        assert!(
                reuse_store
                    .batch_get_theorem_shards(&raw_keys, "trusted")?
                    .is_empty(),
                "raw unattested shard keys must remain absent so unattested batch callers cannot trust them"
            );

        // Queue is empty: any HTTP call would hit default 500 and fail!
        scripted.lock().unwrap_or_else(|e| e.into_inner()).clear();
        let second_file_val = run_check_command_inner(
            &mut reuse_store,
            true,
            true,
            false,
            false,
            mod_file.clone(),
            None,
            proj.clone(),
            Some(2),
            false,
            Some(remote_url.clone()),
            false,
        )?;
        assert_eq!(second_file_val["status"], "all_shards_cached");
        assert_eq!(second_file_val["shard_hits"], 2);
        assert_eq!(second_file_val["shard_misses"], 0);
        // Every shard hit: nothing owed, and the arm still reports its persistence field.
        assert_receipts_fields(&second_file_val, true, "not_due");

        // A warm hit answers before the remote search path is derived: with that
        // derivation failing as a store error would, the hit still answers, and the
        // derivation is never entered.
        let resolve_probe = RemoteLeanPathProbe::new(true);
        let warm_remote_decl_hit = run_check_command_inner(
            &mut reuse_store,
            true,
            true,
            false,
            false,
            mod_file.clone(),
            Some("PostAtt.thm2".to_string()),
            proj.clone(),
            None,
            false,
            Some(remote_url.clone()),
            false,
        )?;
        assert_eq!(
            resolve_probe.entries(),
            0,
            "a warm --decl hit must not derive the remote search path"
        );
        drop(resolve_probe);
        assert_eq!(warm_remote_decl_hit["status"], "theorem_cache_hit");
        assert_receipts_fields(&warm_remote_decl_hit, true, "not_due");

        let warm_local_decl_hit = run_check_command_inner(
            &mut reuse_store,
            true,
            true,
            false,
            false,
            mod_file.clone(),
            Some("PostAtt.thm1".to_string()),
            proj.clone(),
            None,
            false,
            None,
            false,
        )?;
        assert_eq!(warm_local_decl_hit["status"], "theorem_cache_hit");
        assert_receipts_fields(&warm_local_decl_hit, true, "not_due");

        // 5) A degraded split never goes remote, and its summary says why. Both calls go
        //    straight to `check_single_file` with the SAME argument list (jobs 2, the
        //    mock remote), each on a fresh store with one ok reply queued; only the split
        //    differs.
        let push_ok_batch_reply = || {
            let mut q = scripted.lock().unwrap_or_else(|e| e.into_inner());
            q.clear();
            q.push_back(MockReply::StatusBody(
                200,
                serde_json::json!({
                    "ok": true,
                    "verified_count": 2,
                    "cache_hits": 0,
                    "elapsed_ms": 3.0,
                    "exit_code": 0,
                    "stdout": "",
                    "stderr": "",
                    "error": null,
                    "verified_decl_types": {
                        "PostAtt.thm1": kth1,
                        "PostAtt.thm2": kth2
                    }
                })
                .to_string(),
            ));
        };
        let queued = || scripted.lock().unwrap_or_else(|e| e.into_inner()).len();
        let kernel_prov = crate::kernel::resolve_kernel_engine(
            crate::kernel::resolve_kernel_selection_from_env(None)?,
            &detect_toolchain(&canon_proj),
        )?;
        // `check_single_file` is called directly, past the run's one kernel decision
        // (`remote_for_kernel`), so the remote below is real only under a kernel a remote
        // verify stands for.
        assert!(
            remote_serves_kernel(&kernel_prov),
            "fixture: the environment's kernel must be one a remote serves, or 5a tests nothing"
        );
        let direct_check = |st: &mut TurboStore, the_split: &splitter::SplitResult| {
            let mut the_src = src.to_string();
            let the_t0 = Instant::now();
            super::single_file::check_single_file(
                st,
                true,
                true,
                false,
                &kernel_prov,
                &the_t0,
                &mod_file,
                &mod_file,
                &canon_file,
                &canon_proj,
                toolchain,
                &mut the_src,
                None,
                the_split,
                0,
                Some(2),
                true,
                Some(remote_url.as_str()),
                false,
                None,
                None,
            )
        };
        // 5a) Positive control: the healthy split through this argument list DOES go
        //     remote (the queued reply is consumed, the mode is the remote one) and stores
        //     rows, so the degraded call's untouched queue below is the degrade's doing,
        //     never a gate this argument list turns off.
        let healthy_direct_cache = tmp_dir.join("healthy_direct_cache");
        let mut healthy_direct_store = TurboStore::open(Some(&healthy_direct_cache))?;
        let rows_before_healthy = count_db_rows(&healthy_direct_store);
        push_ok_batch_reply();
        let healthy_val = direct_check(&mut healthy_direct_store, &split)?;
        assert_eq!(queued(), 0, "control: the healthy split sends its request");
        assert_eq!(healthy_val["mode"], "remote_coalesced_shards");
        assert_receipts_fields(&healthy_val, true, "stored");
        assert_ne!(
            count_db_rows(&healthy_direct_store),
            rows_before_healthy,
            "control: the healthy remote verify mints rows"
        );
        // 5b) The degraded split: the one the check builds when its dep list folded a
        //     degraded hash, so every shard key carries the marker. The call has 5a's
        //     remote shape, so the decline lands in the parallel-shards block, which
        //     reports `coalesced_shards` when its batch attempt succeeds and
        //     `parallel_shards` otherwise; neither reads a fresh dep list, so the split's
        //     own flag is the only degrade input, as in a production run whose dep list
        //     degraded.
        let degraded_cache = tmp_dir.join("degraded_split_cache");
        let mut degraded_store = TurboStore::open(Some(&degraded_cache))?;
        let reason = crate::lake_build::DegradeReason::InvalidProjectLibDirs.as_str();
        let degraded_split = split_lean_source(src, &[marked_test_key(reason)]);
        assert!(
            degraded_split.deps_degraded(),
            "fixture: a marked dep hash degrades the split"
        );
        let rows_before_degraded = count_db_rows(&degraded_store);
        push_ok_batch_reply();
        let degraded_val = direct_check(&mut degraded_store, &degraded_split)?;
        assert_eq!(queued(), 1, "a degraded split must send no remote request");
        let local_modes = ["parallel_shards", "coalesced_shards"];
        assert!(
            local_modes.iter().any(|m| degraded_val["mode"] == *m),
            "a degraded split verifies on a local shard arm: {degraded_val}"
        );
        assert_receipts_fields(&degraded_val, false, "skipped_degraded");
        assert_eq!(degraded_val["degrade_reason"], reason);
        // The store-side belt, end to end and independent of any key derivation or read
        // filter: the store's own row counts do not move.
        assert_eq!(
            count_db_rows(&degraded_store),
            rows_before_degraded,
            "a degraded split must leave no row, raw or attested"
        );
        // 5c) What `persisted: false` promises: a repeat of the same degraded call finds
        //     nothing to reuse, re-verifies every shard, and says so again.
        let repeat_val = direct_check(&mut degraded_store, &degraded_split)?;
        assert_eq!(queued(), 1, "the repeat sends no remote request either");
        assert!(
            local_modes.iter().any(|m| repeat_val["mode"] == *m),
            "the repeat verifies on a local shard arm: {repeat_val}"
        );
        assert_eq!(repeat_val["shard_hits"], 0, "a degraded run leaves nothing to hit");
        assert_eq!(
            repeat_val["shard_misses"],
            degraded_split.shards.len(),
            "the repeat re-verifies every shard"
        );
        assert_receipts_fields(&repeat_val, false, "skipped_degraded");
        assert_eq!(count_db_rows(&degraded_store), rows_before_degraded);

        Ok(())
    })();

    stop.store(true, Ordering::Release);
    let _ = server_handle.join();
    let _ = fs::remove_dir_all(&tmp_dir);
    test_res
}

/// The directory's remote cross-file arm end to end, driven through `check_directory`
/// itself (`run_check_command_inner` on a directory) against a mock remote that records
/// every request. The fixture is one strictly clean, shardable module of two theorems with
/// distinct statements, built so the cross-file arm can import its `.olean`. Each run reads
/// its summary, the items the mock saw, and how many times the directory confirmed
/// declaration identities:
/// 1. A first run sends both shards, each with its own confirmed kernel type, and reads
///    (true, stored) with no `remote_unmirrored`; the remote branch confirmed the file once.
/// 2. A repeat run serves both attested rows as hits, takes the zero-miss path and sends
///    nothing; the lookup confirmed the file once and paired each hash with its own shard.
/// 3. With the second theorem's attested row replaced by one recording another hash, the
///    lookup serves the first theorem and sends only the second, with the hash the lookup's
///    own confirmation gave it, and the run reads (true, stored) without confirming again.
/// 4. With that stale row planted again and the confirmation made to fail, no attested row
///    serves, both items go with no expected type, and the run reads (false, partial) with
///    `remote_unmirrored` 2; the failed file is not confirmed a second time.
/// 5. On a store with no attested rows and the confirmation failing, the remote branch's own
///    confirmation fails, and the run reads the same partial outcome without failing.
///
/// The failure is the directory's test-only switch (`KernelTypeConfirmProbe`), because a
/// module that builds also confirms: the identity probe stubs only theorem proofs and falls
/// back to the full declaration. The mock attests each item under its plain decl name. The
/// test needs a Lean toolchain to build the fixture and confirm identities, and skips without
/// one, as the remote single-file test above does.
#[test]
fn directory_remote_arm_serves_attested_rows_and_sends_expected_kernel_types() -> Result<()> {
    use super::directory::KernelTypeConfirmProbe;
    use std::io::{Read, Write};
    use std::net::TcpListener;
    use std::sync::{
        atomic::{AtomicBool, Ordering},
        Arc, Mutex,
    };

    // The fixture root binds before the env lock: its first use takes the lock.
    let fixture_root = session_fixture_root();
    let _guard = crate::pack::tests::env_test_lock()
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let toolchain = include_str!("../../../../lean/lean-toolchain").trim();
    let tmp_dir = fixture_root.join(format!(
        "turbo_dir_remote_attested_{}_{}",
        std::process::id(),
        pack::next_tmp_id()
    ));
    let _ = fs::remove_dir_all(&tmp_dir);
    let proj = tmp_dir.join("proj");
    fs::create_dir_all(proj.join("Mathlib"))?;
    fs::create_dir_all(proj.join("Mods"))?;
    fs::write(proj.join("lean-toolchain"), format!("{toolchain}\n"))?;
    fs::write(
        proj.join("lakefile.toml"),
        "name = \"dir_att_pkg\"\ndefaultTargets = [\"Mathlib\", \"Mods\"]\n\n[[lean_lib]]\nname = \"Mathlib\"\nglobs = [\"Mathlib.+\"]\n\n[[lean_lib]]\nname = \"Mods\"\nglobs = [\"Mods.+\"]\n",
    )?;
    fs::write(proj.join("Mathlib/Dummy.lean"), "def dummyMath : Nat := 1\n")?;
    let src = "import Mathlib.Dummy\nnamespace DirAtt\ntheorem thm1 : 2 + 2 = 4 := rfl\ntheorem thm2 : 3 + 3 = 6 := rfl\nend DirAtt\n";
    let mod_file = proj.join("Mods/A.lean");
    fs::write(&mod_file, src)?;
    let mods_dir = proj.join("Mods");

    let store_root = tmp_dir.join("store");
    let fresh_root = tmp_dir.join("fresh_store");
    let mut store = TurboStore::open(Some(&store_root))?;
    let Ok((_ev, lean_bin)) = crate::pack::resolve_server_lean_env_and_bin(&store, toolchain, "")
    else {
        eprintln!("skipping the toolchain cell at {}:{}: no Lean toolchain", file!(), line!());
        drop(store);
        let _ = fs::remove_dir_all(&tmp_dir);
        return Ok(());
    };
    if !lean_bin.exists() && Command::new(&lean_bin).arg("--version").output().is_err() {
        eprintln!("skipping the toolchain cell at {}:{}: no working Lean binary", file!(), line!());
        drop(store);
        let _ = fs::remove_dir_all(&tmp_dir);
        return Ok(());
    }
    crate::module_builder::reset_lake_inputs_tag_memo();
    crate::lake_build::run_build_command(
        &mut store,
        false,
        Vec::new(),
        proj.clone(),
        "trusted".to_string(),
        0,
        false,
    )?;
    assert!(
        proj.join(".lake/build/lib/lean/Mods/A.olean").is_file(),
        "fixture: the build left the module's .olean"
    );

    // The kernel types the remote attests, from the same confirmation call the directory
    // makes, and the names the arm puts on the wire (rooted) and in its read-back.
    let canon_proj = proj.canonicalize().unwrap_or_else(|_| proj.clone());
    let canon_file = mod_file.canonicalize().unwrap_or_else(|_| mod_file.clone());
    let local_lean_path = resolve_remote_lean_path(&canon_proj, None);
    let dep_hashes = compute_imported_olean_interface_hashes(
        src,
        &canon_proj,
        (!local_lean_path.is_empty()).then_some(local_lean_path.as_str()),
    );
    let split = split_lean_source(src, &dep_hashes);
    assert_eq!(split.shards.len(), 2, "fixture: two theorem shards");
    assert!(
        split.eligible_for_sharding && split.hygiene.is_clean_for_certification(),
        "fixture: a strictly clean module that is eligible for sharding"
    );
    let shard_refs: Vec<&splitter::TheoremShard> = split.shards.iter().collect();
    let kths: Vec<String> = confirm_file_decl_identities_with_budget(
        src,
        &shard_refs,
        &canon_proj,
        &canon_file,
        false,
        None,
    )?
    .into_iter()
    .map(|id| id.kernel_type_hash)
    .collect();
    assert_eq!(kths.len(), 2);
    assert_ne!(
        kths[0], kths[1],
        "fixture: distinct statements, so a hash paired with the wrong shard is caught"
    );
    let rooted: Vec<String> = split.shards.iter().map(|s| s.rooted_name()).collect();
    let decls: Vec<String> = split.shards.iter().map(|s| s.decl_name().to_string()).collect();
    // The cross-file arm's preconditions, so a route that never opens reads as a fixture
    // failure here rather than as a wrong summary below.
    assert!(
        crate::lake_build::load_verified_project_manifest(&canon_proj).is_some(),
        "fixture: the build left a verified source manifest"
    );
    assert!(
        crate::lake_build::resolve_replayed_prebuilt_module_import(&store, &canon_proj, &canon_file)
            .is_some(),
        "fixture: the module's .olean is replayed in this store"
    );
    let names: HashSet<String> = rooted.iter().cloned().collect();
    assert!(
        splitter::can_use_fast_olean_import(src, &names),
        "fixture: the module's theorems can be checked by importing its .olean"
    );
    drop(store);

    let copy_dir_recursive = |from: &Path, to: &Path| -> Result<()> {
        let mut stack = vec![(from.to_path_buf(), to.to_path_buf())];
        while let Some((src_d, dst_d)) = stack.pop() {
            fs::create_dir_all(&dst_d)?;
            for ent in fs::read_dir(&src_d)? {
                let ent = ent?;
                let p = ent.path();
                let target = dst_d.join(ent.file_name());
                if p.is_dir() {
                    stack.push((p, target));
                } else if p.is_file() {
                    fs::copy(&p, &target)?;
                }
            }
        }
        Ok(())
    };
    // A copy taken before any check: no attested rows, the build's replay records kept.
    copy_dir_recursive(&store_root, &fresh_root)?;

    // The mock remote: it records each request body and answers with the next queued body,
    // or with a 500 when none is queued. The request is read in full before the reply.
    let listener = TcpListener::bind("127.0.0.1:0")?;
    listener.set_nonblocking(true)?;
    let remote_url = format!("http://{}", listener.local_addr()?);
    let replies: Arc<Mutex<std::collections::VecDeque<String>>> =
        Arc::new(Mutex::new(std::collections::VecDeque::new()));
    let requests: Arc<Mutex<Vec<String>>> = Arc::new(Mutex::new(Vec::new()));
    let stop = Arc::new(AtomicBool::new(false));
    let replies_bg = Arc::clone(&replies);
    let requests_bg = Arc::clone(&requests);
    let stop_bg = Arc::clone(&stop);
    let server_handle = std::thread::spawn(move || {
        while !stop_bg.load(Ordering::Acquire) {
            match listener.accept() {
                Ok((mut stream, _)) => {
                    let _ = stream.set_nonblocking(false);
                    let _ = stream.set_read_timeout(Some(std::time::Duration::from_secs(5)));
                    let mut request = Vec::new();
                    let mut chunk = [0u8; 8192];
                    let body_start = loop {
                        if let Some(end) = request.windows(4).position(|w| w == b"\r\n\r\n") {
                            let head =
                                String::from_utf8_lossy(&request[..end]).to_ascii_lowercase();
                            let body_len = head
                                .lines()
                                .find_map(|l| l.strip_prefix("content-length:"))
                                .and_then(|v| v.trim().parse::<usize>().ok())
                                .unwrap_or(0);
                            if request.len() >= end + 4 + body_len {
                                break Some(end + 4);
                            }
                        }
                        match stream.read(&mut chunk) {
                            Ok(0) | Err(_) => break None,
                            Ok(n) => request.extend_from_slice(&chunk[..n]),
                        }
                    };
                    if let Some(start) = body_start {
                        requests_bg
                            .lock()
                            .unwrap_or_else(|e| e.into_inner())
                            .push(String::from_utf8_lossy(&request[start..]).into_owned());
                    }
                    let queued = replies_bg
                        .lock()
                        .unwrap_or_else(|e| e.into_inner())
                        .pop_front();
                    let (status, body) = match queued {
                        Some(body) => ("200 OK", body),
                        None => ("500 Internal Server Error", "unexpected request".to_string()),
                    };
                    let resp = format!(
                        "HTTP/1.1 {status}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                        body.len()
                    );
                    let _ = stream.write_all(resp.as_bytes());
                }
                Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                    std::thread::sleep(std::time::Duration::from_millis(5));
                }
                Err(_) => break,
            }
        }
    });

    // An ok reply attesting the given shards, each under its plain decl name.
    let ok_reply = |attested: &[usize]| -> String {
        let types: serde_json::Map<String, serde_json::Value> = attested
            .iter()
            .map(|&i| (decls[i].clone(), serde_json::Value::String(kths[i].clone())))
            .collect();
        serde_json::json!({
            "ok": true,
            "verified_count": attested.len(),
            "cache_hits": 0,
            "elapsed_ms": 1.0,
            "exit_code": 0,
            "stdout": "",
            "stderr": "",
            "error": null,
            "verified_decl_types": types
        })
        .to_string()
    };
    let queue_reply = |body: String| {
        replies
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .push_back(body)
    };
    let request_count = || requests.lock().unwrap_or_else(|e| e.into_inner()).len();
    // The (decl name, shard key, expected kernel type) of each item of the `n`th request.
    let sent_items = |n: usize| -> Vec<(String, String, Option<String>)> {
        let bodies = requests.lock().unwrap_or_else(|e| e.into_inner());
        let req: serde_json::Value =
            serde_json::from_str(&bodies[n]).expect("the mock saw a JSON request");
        req["items"]
            .as_array()
            .expect("the request carries items")
            .iter()
            .map(|item| {
                (
                    item["decl_name"].as_str().unwrap_or_default().to_string(),
                    item["shard_key"].as_str().unwrap_or_default().to_string(),
                    item["expected_kernel_type_hash"].as_str().map(str::to_string),
                )
            })
            .collect()
    };
    let check = |store: &mut TurboStore| -> Result<serde_json::Value> {
        run_check_command_inner(
            store,
            true,
            true,
            false,
            false,
            mods_dir.clone(),
            None,
            proj.clone(),
            Some(2),
            false,
            Some(remote_url.clone()),
            false,
        )
    };
    // Replaces a shard's attested row with one recording another kernel type hash.
    let stale_kth = "0".repeat(64);
    let plant_stale = |store: &mut TurboStore, shard_key: &str, idx: usize| -> Result<()> {
        let attested_key = pack::client_attested_receipt_key(shard_key);
        let receipt = make_attested_shard_receipt_bytes(
            &decls[idx],
            "",
            "",
            "",
            db::now_unix(),
            Some(&stale_kth),
        )?;
        store.put_theorem_shard(toolchain, &attested_key, &decls[idx], &receipt, 1)?;
        assert!(
            super::directory::attested_row_serves(store, &attested_key, &decls[idx], &stale_kth),
            "fixture: the planted row is in place"
        );
        assert!(
            !super::directory::attested_row_serves(store, &attested_key, &decls[idx], &kths[idx]),
            "fixture: the planted row replaced the one that served"
        );
        Ok(())
    };

    let test_res = (|| -> Result<()> {
        let mut store = TurboStore::open(Some(&store_root))?;

        // 1) The first run goes remote with both expected kernel types and stores.
        let probe = KernelTypeConfirmProbe::new(false);
        queue_reply(ok_reply(&[0, 1]));
        let first = check(&mut store)?;
        assert_eq!(first["mode"], "remote_cross_file_coalesced_shards", "{first}");
        assert_eq!(first["shard_hits"], 0, "{first}");
        assert_eq!(first["shard_misses"], 2, "{first}");
        assert_receipts_fields(&first, true, "stored");
        assert!(first.get("remote_unmirrored").is_none(), "{first}");
        assert_eq!(probe.entries(), 1, "the remote branch confirms the file once");
        drop(probe);
        assert_eq!(request_count(), 1);
        let sent = sent_items(0);
        assert_eq!(sent.len(), 2, "{sent:?}");
        let sent_types: HashSet<(String, Option<String>)> =
            sent.iter().map(|(d, _, kth)| (d.clone(), kth.clone())).collect();
        let want_types: HashSet<(String, Option<String>)> = rooted
            .iter()
            .cloned()
            .zip(kths.iter().cloned().map(Some))
            .collect();
        assert_eq!(sent_types, want_types, "each item carries its own shard's kernel type");
        let thm2_key = sent
            .iter()
            .find(|(d, _, _)| *d == rooted[1])
            .map(|(_, k, _)| k.clone())
            .expect("the second theorem was sent");

        // 2) A repeat run serves both attested rows and sends nothing.
        let probe = KernelTypeConfirmProbe::new(false);
        let second = check(&mut store)?;
        assert_eq!(second["status"], "all_shards_cached", "{second}");
        assert_eq!(second["shard_hits"], 2, "{second}");
        assert_eq!(second["shard_misses"], 0, "{second}");
        assert_receipts_fields(&second, true, "not_due");
        assert_eq!(probe.entries(), 1, "the lookup confirms the file once");
        drop(probe);
        assert_eq!(request_count(), 1, "a run whose shards all hit sends nothing");

        // 3) A stale row for the second theorem: only it goes, with the lookup's hash.
        plant_stale(&mut store, &thm2_key, 1)?;
        let probe = KernelTypeConfirmProbe::new(false);
        queue_reply(ok_reply(&[1]));
        let third = check(&mut store)?;
        assert_eq!(third["mode"], "remote_cross_file_coalesced_shards", "{third}");
        assert_eq!(third["shard_hits"], 1, "{third}");
        assert_eq!(third["shard_misses"], 1, "{third}");
        assert_receipts_fields(&third, true, "stored");
        assert!(third.get("remote_unmirrored").is_none(), "{third}");
        assert_eq!(
            probe.entries(),
            1,
            "the lookup's confirmation also gives the request its expected type"
        );
        drop(probe);
        assert_eq!(request_count(), 2);
        assert_eq!(
            sent_items(1),
            vec![(rooted[1].clone(), thm2_key.clone(), Some(kths[1].clone()))]
        );

        // 4) The lookup's confirmation fails: nothing attested serves, and the file is not
        //    confirmed again before the request.
        plant_stale(&mut store, &thm2_key, 1)?;
        let probe = KernelTypeConfirmProbe::new(true);
        queue_reply(ok_reply(&[0, 1]));
        let fourth = check(&mut store)?;
        assert_eq!(fourth["mode"], "remote_cross_file_coalesced_shards", "{fourth}");
        assert_eq!(fourth["shard_hits"], 0, "{fourth}");
        assert_eq!(fourth["shard_misses"], 2, "{fourth}");
        assert_receipts_fields(&fourth, false, "partial");
        assert_eq!(fourth["remote_unmirrored"], 2, "{fourth}");
        assert_eq!(
            probe.entries(),
            1,
            "a file whose confirmation failed in the lookup is not confirmed again"
        );
        drop(probe);
        assert_eq!(request_count(), 3);
        let sent = sent_items(2);
        assert_eq!(sent.len(), 2, "{sent:?}");
        assert!(sent.iter().all(|(_, _, kth)| kth.is_none()), "{sent:?}");
        drop(store);

        // 5) No attested rows and a failing confirmation: the remote branch's own
        //    confirmation fails, and the run still verifies.
        let mut fresh = TurboStore::open(Some(&fresh_root))?;
        assert!(
            crate::lake_build::resolve_replayed_prebuilt_module_import(
                &fresh,
                &canon_proj,
                &canon_file
            )
            .is_some(),
            "fixture: the copy keeps the build's replay records"
        );
        let probe = KernelTypeConfirmProbe::new(true);
        queue_reply(ok_reply(&[0, 1]));
        let fifth = check(&mut fresh)?;
        assert_eq!(fifth["mode"], "remote_cross_file_coalesced_shards", "{fifth}");
        assert_eq!(fifth["shard_misses"], 2, "{fifth}");
        assert_receipts_fields(&fifth, false, "partial");
        assert_eq!(fifth["remote_unmirrored"], 2, "{fifth}");
        assert_eq!(probe.entries(), 1, "the remote branch confirms the file once");
        drop(probe);
        assert_eq!(request_count(), 4);
        let sent = sent_items(3);
        assert_eq!(sent.len(), 2, "{sent:?}");
        assert!(sent.iter().all(|(_, _, kth)| kth.is_none()), "{sent:?}");
        Ok(())
    })();

    stop.store(true, Ordering::Release);
    let _ = server_handle.join();
    let _ = fs::remove_dir_all(&tmp_dir);
    test_res
}

/// A one-reply HTTP server on loopback: it answers the first request with `body` and
/// reports how many requests it served. The accept loop is nonblocking with a deadline
/// (the scripted mock's shape above), so a caller that never sends a request makes the
/// join return 0 and the test go red, never hang; the request is read in full (headers,
/// then `Content-Length` body bytes) before the reply, so no unread request bytes can turn
/// the close into a reset the client sees before the reply.
fn spawn_one_reply_server(
    body: String,
) -> std::io::Result<(String, std::thread::JoinHandle<usize>)> {
    use std::io::{Read, Write};
    let listener = std::net::TcpListener::bind("127.0.0.1:0")?;
    listener.set_nonblocking(true)?;
    let url = format!("http://{}", listener.local_addr()?);
    let handle = std::thread::spawn(move || {
        let deadline = Instant::now() + std::time::Duration::from_secs(30);
        let mut stream = loop {
            match listener.accept() {
                Ok((stream, _)) => break stream,
                Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                    if Instant::now() >= deadline {
                        return 0;
                    }
                    std::thread::sleep(std::time::Duration::from_millis(5));
                }
                Err(_) => return 0,
            }
        };
        let _ = stream.set_nonblocking(false);
        let _ = stream.set_read_timeout(Some(std::time::Duration::from_secs(5)));
        let mut request = Vec::new();
        let mut chunk = [0u8; 8192];
        loop {
            let head_end = request.windows(4).position(|w| w == b"\r\n\r\n");
            if let Some(end) = head_end {
                let head = String::from_utf8_lossy(&request[..end]).to_ascii_lowercase();
                let body_len = head
                    .lines()
                    .find_map(|l| l.strip_prefix("content-length:"))
                    .and_then(|v| v.trim().parse::<usize>().ok())
                    .unwrap_or(0);
                if request.len() >= end + 4 + body_len {
                    break;
                }
            }
            match stream.read(&mut chunk) {
                Ok(0) | Err(_) => break,
                Ok(n) => request.extend_from_slice(&chunk[..n]),
            }
        }
        let resp = format!(
            "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
            body.len()
        );
        let _ = stream.write_all(resp.as_bytes());
        1
    });
    Ok((url, handle))
}

/// The offload helper under a marked wire key, end to end through its own local publish:
/// an ok reply that type-attests every item mints a client-attested row for the healthy
/// item and NONE for the marked one (the batch entrance refuses the marker riding inside
/// the attested key). The healthy item is the positive control that the publish path is
/// live. It also pins that the helper mints no row under a PLAIN key, so every lookup,
/// the directory's included, serves its rows only through the attested form and its
/// kernel type test. No Lean toolchain is involved.
///
/// The read-back half calls `items_lookup_would_not_serve` directly, with names drawn from
/// real namespaced shards the way the keyed arms draw them (the item carries the rooted
/// name, the pair carries `decl_name()`). It is a pin of the read-back's and the helper's
/// behavior on those names, not a red-first proof of how the arms build their pairs: it
/// never runs the arms, and the arms' pairing is one-to-one by construction, so no input
/// seen from outside tells it from a pairing that zipped two lists built from the same
/// shards in the same order.
#[test]
fn offload_batch_marked_keys_store_no_local_rows() -> Result<()> {
    // The session root binds before the env lock: its first use takes the lock.
    let fixture_root = session_fixture_root();
    let _guard = crate::pack::tests::env_test_lock()
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let dir = fixture_root.join(format!(
        "turbo_offload_marked_{}_{}",
        std::process::id(),
        pack::next_tmp_id()
    ));
    let _ = fs::remove_dir_all(&dir);
    let mut store = TurboStore::open(Some(&dir.join("store")))?;
    let healthy_kth = "1".repeat(64);
    let marked_kth = "2".repeat(64);
    let item = |key: &str, decl: &str, kth: &str| pack::CheckShardBatchItem {
        shard_key: key.to_string(),
        decl_name: decl.to_string(),
        prefix_env_hash: String::new(),
        stmt_hash: String::new(),
        proof_hash: String::new(),
        expected_kernel_type_hash: Some(kth.to_string()),
    };
    // Real shards, so each item carries the rooted name production sends and the read-back
    // below pairs it with the name production passes, the shard's own `decl_name()`.
    let off = split_lean_source(
        "namespace Off\ntheorem healthy : True := True.intro\ntheorem marked : True := True.intro\ntheorem stale : True := True.intro\nend Off\n",
        &[],
    );
    let find = |n: &str| {
        off.shards
            .iter()
            .position(|s| s.decl_name() == n)
            .expect("fixture: the split names its shards by namespace")
    };
    let healthy = &off.shards[find("Off.healthy")];
    let marked = &off.shards[find("Off.marked")];
    let stale = &off.shards[find("Off.stale")];
    let healthy_key = "healthy-shard-key";
    let marked_key = marked_test_key(crate::lake_build::DegradeReason::InvalidProjectLibDirs.as_str());
    let items = vec![
        item(healthy_key, &healthy.rooted_name(), &healthy_kth),
        item(&marked_key, &marked.rooted_name(), &marked_kth),
    ];
    let body = serde_json::json!({
        "ok": true,
        "verified_count": 2,
        "cache_hits": 0,
        "elapsed_ms": 1.0,
        "exit_code": 0,
        "stdout": "",
        "stderr": "",
        "error": null,
        "verified_decl_types": {
            "Off.healthy": healthy_kth,
            "Off.marked": marked_kth
        }
    })
    .to_string();
    let (url, server) = spawn_one_reply_server(body)?;
    let resp = pack::offload_check_shards_batch_http(
        &mut store,
        &url,
        &items,
        "theorem offloaded : True := trivial",
        "trusted",
        "leanprover/lean4:v4.36.0",
        "",
        &[],
    )?;
    assert_eq!(server.join().expect("server thread"), 1);
    assert!(resp.ok);
    assert!(
        store.has_theorem_shard(&pack::client_attested_receipt_key(healthy_key)),
        "positive control: the healthy item's attested row landed"
    );
    assert!(
        !store.has_theorem_shard(&pack::client_attested_receipt_key(&marked_key)),
        "the marked item's attested row must be refused at the entrance"
    );
    assert!(!store.has_theorem_shard(&marked_key));
    assert!(
        !store.has_theorem_shard(healthy_key),
        "the helper mints no plain-key row, so a plain-key lookup finds none"
    );
    // The raw tables, past every read filter: no row of either table names the marked
    // item's attested key, while the healthy item's attested key has a row in each (the
    // control that the count reads the tables the publish writes).
    let raw_rows = |key: &str| -> Result<(i64, i64)> {
        let actions = store.conn.query_row(
            "SELECT COUNT(*) FROM actions WHERE action_key = ?1",
            [key],
            |r| r.get(0),
        )?;
        let outputs = store.conn.query_row(
            "SELECT COUNT(*) FROM action_outputs WHERE action_key = ?1",
            [key],
            |r| r.get(0),
        )?;
        Ok((actions, outputs))
    };
    assert_eq!(raw_rows(&pack::client_attested_receipt_key(&marked_key))?, (0, 0));
    let (healthy_actions, healthy_outputs) =
        raw_rows(&pack::client_attested_receipt_key(healthy_key))?;
    assert!(
        healthy_actions > 0 && healthy_outputs > 0,
        "control: the healthy attested row is in both raw tables"
    );
    // The read-back a keyed remote summary rests on, over the same reply. Each item rides
    // with its shard's own `decl_name()`, as the arms pair them.
    let lookup = |store: &TurboStore,
                  its: &[(&pack::CheckShardBatchItem, &crate::splitter::TheoremShard)],
                  attested: bool| {
        let pairs: Vec<(&pack::CheckShardBatchItem, &str)> =
            its.iter().map(|(i, s)| (*i, s.decl_name())).collect();
        items_lookup_would_not_serve(store, &pairs, attested, &dir)
    };
    let both = [(&items[0], healthy), (&items[1], marked)];
    // It applies the single-file lookup's own test to either key form, so the healthy item
    // counts as stored through its attested row and only the marked one is missing: that
    // arm notes partial, never stored.
    assert_eq!(lookup(&store, &both, true), 1);
    // Where the lookup reads no attested form (a file checked with `--allow-sorry`), the
    // healthy item's attested row serves nothing, so it is missing too.
    assert_eq!(
        lookup(&store, &both, false),
        2,
        "an attested row the lookup does not read is not a stored receipt"
    );
    // A row is not a receipt: a planted plain-key row whose receipt records another kernel
    // type hash is one the lookup would invalidate and re-verify, so the read-back counts
    // its item as missing, though the row is there. Controls: the same row read with the
    // hash it records serves, under either attested setting since it is the plain form, and
    // an item with no expected hash never does.
    let stale_kth = "3".repeat(64);
    let stale_key = "stale-shard-key";
    let stale_receipt = make_attested_shard_receipt_bytes(
        stale.decl_name(),
        "",
        "",
        "",
        db::now_unix(),
        Some(&stale_kth),
    )?;
    store.put_theorem_shard(
        "leanprover/lean4:v4.36.0",
        stale_key,
        stale.decl_name(),
        &stale_receipt,
        1,
    )?;
    assert!(store.has_theorem_shard(stale_key), "fixture: the planted row is there");
    let wanted_kth = "4".repeat(64);
    let wanted = item(stale_key, &stale.rooted_name(), &wanted_kth);
    assert_eq!(
        lookup(&store, &[(&wanted, stale)], true),
        1,
        "a row whose receipt records another kernel type hash is not stored"
    );
    let recorded = item(stale_key, &stale.rooted_name(), &stale_kth);
    for attested in [true, false] {
        assert_eq!(
            lookup(&store, &[(&recorded, stale)], attested),
            0,
            "control: the same plain row read with the hash it records serves"
        );
    }
    let mut no_hash = item(stale_key, &stale.rooted_name(), &stale_kth);
    no_hash.expected_kernel_type_hash = None;
    assert_eq!(lookup(&store, &[(&no_hash, stale)], true), 1);
    // A read-back that fails (the table it reads is gone) counts every item as missing,
    // so a verified healthy batch notes partial instead of failing the check.
    let healthy_only = &items[..1];
    assert_eq!(
        lookup(&store, &both[..1], true),
        0,
        "control: the healthy row reads back before the table is dropped"
    );
    store.conn.execute_batch("DROP TABLE action_outputs")?;
    let unstored = lookup(&store, &both[..1], true);
    assert_eq!(unstored, healthy_only.len());
    let mut out = serde_json::json!({});
    assert!(!note_wire_receipts_persisted(
        &mut out,
        healthy_only,
        unstored,
        &dir
    ));
    assert_receipts_fields(&out, false, "partial");
    drop(store);
    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

/// The directory lookup's test on a shard's client-attested row
/// (`directory::attested_row_serves`), over rows planted the way the offload helper leaves
/// them: a row whose receipt names the shard's decl and the kernel type hash the run
/// confirmed serves; the same row read with another hash, or for another decl, does not; a
/// key with no row never does, and a plain row under the same shard key does not stand in
/// for the attested one. No Lean toolchain is involved.
#[test]
fn directory_attested_row_serves_only_its_decl_and_kernel_type() -> Result<()> {
    // The fixture root binds before the env lock: its first use takes the lock.
    let fixture_root = session_fixture_root();
    let _guard = crate::pack::tests::env_test_lock()
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let dir = fixture_root.join(format!(
        "turbo_dir_attested_{}_{}",
        std::process::id(),
        pack::next_tmp_id()
    ));
    let _ = fs::remove_dir_all(&dir);
    let mut store = TurboStore::open(Some(&dir.join("store")))?;
    let toolchain = "leanprover/lean4:v4.36.0";
    let split = split_lean_source(
        "namespace DirAtt\ntheorem one : True := True.intro\ntheorem two : True := True.intro\nend DirAtt\n",
        &[],
    );
    let shard = |n: &str| {
        split
            .shards
            .iter()
            .find(|s| s.decl_name() == n)
            .expect("fixture: the split names its shards by namespace")
    };
    let one = shard("DirAtt.one");
    let two = shard("DirAtt.two");
    let kth = "5".repeat(64);
    let receipt = |decl: &str| {
        make_attested_shard_receipt_bytes(decl, "", "", "", db::now_unix(), Some(&kth))
    };
    let attested_key = pack::client_attested_receipt_key("dir-attested-shard-key");
    store.put_theorem_shard(
        toolchain,
        &attested_key,
        one.decl_name(),
        &receipt(one.decl_name())?,
        1,
    )?;
    assert!(store.has_theorem_shard(&attested_key), "fixture: the planted row is there");
    assert!(
        super::directory::attested_row_serves(&store, &attested_key, one.decl_name(), &kth),
        "a row naming the shard's decl and its confirmed kernel type hash serves"
    );
    assert!(
        !super::directory::attested_row_serves(
            &store,
            &attested_key,
            one.decl_name(),
            &"6".repeat(64)
        ),
        "a row recording another kernel type hash does not serve"
    );
    assert!(
        !super::directory::attested_row_serves(&store, &attested_key, two.decl_name(), &kth),
        "a row naming another decl does not serve"
    );
    let absent = pack::client_attested_receipt_key("dir-absent-shard-key");
    assert!(!super::directory::attested_row_serves(&store, &absent, one.decl_name(), &kth));
    // A plain row with the right receipt, and no attested row beside it: the attested
    // key's test reads the attested row only.
    let plain_key = "dir-plain-only-shard-key";
    store.put_theorem_shard(
        toolchain,
        plain_key,
        one.decl_name(),
        &receipt(one.decl_name())?,
        1,
    )?;
    assert!(store.has_theorem_shard(plain_key), "fixture: the planted plain row is there");
    assert!(!super::directory::attested_row_serves(
        &store,
        &pack::client_attested_receipt_key(plain_key),
        one.decl_name(),
        &kth
    ));
    drop(store);
    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

/// The healthy remote directory case through the read-back and the note, as the
/// directory's remote arm calls them (the arm itself needs a remote and a toolchain): once a
/// remote verify has left an attested row for every item under the kernel type hash the
/// item carried, the read-back with the attested form served (a run without
/// `--allow-sorry`) finds every item served, so the note reads (true, stored) with no
/// `remote_unmirrored` and the miss line says "cached". The same rows under the
/// `--allow-sorry` read-back serve nothing, so every item is unmirrored and the note reads
/// partial; and an item sent with no expected type (its file's identity confirmation
/// failed) is unmirrored even beside its row.
#[test]
fn directory_remote_read_back_serves_attested_rows_as_stored() -> Result<()> {
    use super::directory::{note_directory_receipts, ShardBatchFacts, WholeRunsPersistence};
    // The fixture root binds before the env lock: its first use takes the lock.
    let fixture_root = session_fixture_root();
    let _guard = crate::pack::tests::env_test_lock()
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let dir = fixture_root.join(format!(
        "turbo_dir_remote_read_back_{}_{}",
        std::process::id(),
        pack::next_tmp_id()
    ));
    let _ = fs::remove_dir_all(&dir);
    let mut store = TurboStore::open(Some(&dir.join("store")))?;
    let split = split_lean_source(
        "namespace DirRemote\ntheorem a : True := True.intro\ntheorem b : True := True.intro\nend DirRemote\n",
        &[],
    );
    assert_eq!(split.shards.len(), 2, "fixture: two shards");
    // The items as the arm builds them (the rooted name on the wire, the confirmed kernel
    // type hash as the expected type), and the rows the offload helper leaves for them.
    let items: Vec<pack::CheckShardBatchItem> = split
        .shards
        .iter()
        .enumerate()
        .map(|(i, s)| pack::CheckShardBatchItem {
            shard_key: format!("dir-remote-shard-{i}"),
            decl_name: s.rooted_name(),
            prefix_env_hash: String::new(),
            stmt_hash: String::new(),
            proof_hash: String::new(),
            expected_kernel_type_hash: Some(format!("{}", i + 7).repeat(64)),
        })
        .collect();
    for (item, s) in items.iter().zip(&split.shards) {
        let receipt = make_attested_shard_receipt_bytes(
            s.decl_name(),
            "",
            "",
            "",
            db::now_unix(),
            item.expected_kernel_type_hash.as_deref(),
        )?;
        store.put_theorem_shard(
            "leanprover/lean4:v4.36.0",
            &pack::client_attested_receipt_key(&item.shard_key),
            s.decl_name(),
            &receipt,
            1,
        )?;
    }
    let lookups: Vec<(&pack::CheckShardBatchItem, &str)> = items
        .iter()
        .zip(split.shards.iter().map(|s| s.decl_name()))
        .collect();
    let note = |unmirrored: usize, served: usize| {
        let mut out = serde_json::json!({});
        let receipts = note_directory_receipts(
            &mut out,
            &WholeRunsPersistence::default(),
            0,
            ShardBatchFacts {
                unmirrored,
                stored: served > 0,
                ..ShardBatchFacts::default()
            },
            &dir,
        );
        (out, receipts)
    };

    let unmirrored = items_lookup_would_not_serve(&store, &lookups, true, &dir);
    assert_eq!(unmirrored, 0, "every attested row serves its item");
    let (out, receipts) = note(unmirrored, lookups.len() - unmirrored);
    assert_receipts_fields(&out, true, "stored");
    assert!(out.get("remote_unmirrored").is_none());
    assert_eq!(receipts.misses_word(), "cached");

    let unmirrored = items_lookup_would_not_serve(&store, &lookups, false, &dir);
    assert_eq!(unmirrored, lookups.len(), "an --allow-sorry lookup serves no attested row");
    let (out, receipts) = note(unmirrored, lookups.len() - unmirrored);
    assert_receipts_fields(&out, false, "partial");
    assert_eq!(out["remote_unmirrored"], lookups.len());
    assert_eq!(receipts.misses_word(), "NOT all persisted");

    let mut unconfirmed = items[0].clone();
    unconfirmed.expected_kernel_type_hash = None;
    let mixed = [(&unconfirmed, lookups[0].1), lookups[1]];
    let unmirrored = items_lookup_would_not_serve(&store, &mixed, true, &dir);
    assert_eq!(unmirrored, 1, "an item with no expected type is not served beside its row");
    let (out, _) = note(unmirrored, mixed.len() - unmirrored);
    assert_receipts_fields(&out, false, "partial");
    assert_eq!(out["remote_unmirrored"], 1);
    drop(store);
    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

/// The remote request's search path from its one derivation (`remote_request_lean_path`):
/// with no project lib dir a warm store's checked row serves it and counts as a hit, a cold
/// open reads no row, and with the lib dir on disk the disk serves it without reading the
/// row, a path dependency outside `.lake/packages` included. A project dir the resolver
/// rejects (a `:` in it, on either branch) answers `None`, the sentinel, never a path for
/// a request. No toolchain is involved.
#[test]
fn remote_request_lean_path_serves_the_row_the_disk_or_none() -> Result<()> {
    // The session root binds before the env lock: its first use takes the lock.
    let fixture_root = session_fixture_root();
    let _guard = crate::pack::tests::env_test_lock()
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let _lp = crate::pack::tests::ScopedEnvVar::unset("LEAN_PATH");
    let _dm = crate::pack::tests::ScopedEnvVar::unset("TURBO_LEAN_DAEMON");
    let root = fixture_root.join(format!(
        "turbo_remote_lp_{}_{}",
        std::process::id(),
        pack::next_tmp_id()
    ));
    let _ = fs::remove_dir_all(&root);
    let dir = root.join("proj");
    fs::create_dir_all(&dir)?;
    let dir = dir.canonicalize()?;
    let store = TurboStore::open(Some(&root.join("store")))?;
    let row_lp = dir.join("row-only/lib").to_str().expect("UTF-8 fixture").to_string();
    let row_src = dir.join("row-only/src").to_str().expect("UTF-8 fixture").to_string();
    store.put_lake_env(
        &TurboStore::compute_lake_env_key(&dir),
        &crate::lake_build::CacheFormLakeEnv::from_raw_for_tests(
            std::collections::HashMap::from([
                ("LEAN_PATH".to_string(), row_lp.clone()),
                ("LEAN_SRC_PATH".to_string(), row_src),
                ("LD_LIBRARY_PATH".to_string(), String::new()),
            ]),
        ),
    )?;
    let entries = |p: &str| p.split(':').map(PathBuf::from).collect::<Vec<_>>();

    let (hit, path) = remote_request_lean_path(&store, &dir, true)?.expect("a real path");
    assert!(hit, "a warm open with no lib dir serves the checked row: {path}");
    assert!(entries(&path).contains(&PathBuf::from(&row_lp)), "{path}");
    let (hit, path) = remote_request_lean_path(&store, &dir, false)?.expect("a real path");
    assert!(!hit && !entries(&path).contains(&PathBuf::from(&row_lp)), "{path}");

    let lib = dir.join(".lake/build/lib/lean");
    fs::create_dir_all(&lib)?;
    let (hit, path) = remote_request_lean_path(&store, &dir, true)?.expect("a real path");
    assert!(!hit, "the disk branch reads no row, so it is never a hit: {path}");
    assert!(entries(&path).contains(&lib), "{path}");
    assert!(!entries(&path).contains(&PathBuf::from(&row_lp)), "{path}");
    // A path dependency outside `.lake/packages` is on the disk branch's path too: the
    // collector reads the manifest's packages wherever they live. (Written after the
    // row assertions: the manifest is a config file, so it moves the env key.)
    let dep_lib = root.join("dep/.lake/build/lib/lean");
    fs::create_dir_all(&dep_lib)?;
    fs::write(
        dir.join("lake-manifest.json"),
        r#"{"version":"1.1.0","packagesDir":".lake/packages","packages":[{"name":"dep","type":"path","dir":"../dep","inherited":false}]}"#,
    )?;
    let (_, path) = remote_request_lean_path(&store, &dir, true)?.expect("a real path");
    assert!(entries(&path).contains(&dep_lib.canonicalize()?), "{path}");

    // The colon case's twin on the store branch: an empty dir with no colon, no lib dir and
    // no row answers a path on a warm open, so the colon dir's `None` below comes from the
    // colon, not from the missing row.
    let plain = root.join("no-colon");
    fs::create_dir_all(&plain)?;
    assert!(
        remote_request_lean_path(&store, &plain, true)?.is_some(),
        "control: the store branch answers a path for a dir the resolver accepts"
    );
    let colon = root.join("has:colon");
    fs::create_dir_all(&colon)?;
    assert!(remote_request_lean_path(&store, &colon, true)?.is_none());
    fs::create_dir_all(colon.join(".lake/build/lib/lean"))?;
    assert!(remote_request_lean_path(&store, &colon, true)?.is_none());

    let _ = fs::remove_dir_all(&root);
    Ok(())
}

#[test]
fn test_check_phase_timings_cover_at_least_90_percent_of_wall() -> Result<()> {
    let fixture_root = session_fixture_root();
    let _guard = crate::pack::tests::env_test_lock()
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let toolchain = include_str!("../../../../lean/lean-toolchain").trim();
    let tmp_dir = fixture_root.join(format!(
        "turbo_check_phase_timings_{}_{}",
        std::process::id(),
        pack::next_tmp_id()
    ));
    let _ = fs::remove_dir_all(&tmp_dir);
    let proj = tmp_dir.join("proj");
    fs::create_dir_all(proj.join("Dep"))?;
    fs::write(proj.join("lean-toolchain"), format!("{toolchain}\n"))?;
    fs::write(
        proj.join("lakefile.toml"),
        "name = \"phase_timing_pkg\"\ndefaultTargets = [\"Dep\", \"Mod\"]\n\n[[lean_lib]]\nname = \"Dep\"\nglobs = [\"Dep.+\"]\n\n[[lean_lib]]\nname = \"Mod\"\n",
    )?;
    fs::write(
        proj.join("Dep/Helper.lean"),
        "def depHelperVal : Nat := 1\n",
    )?;
    let mod_file = proj.join("Mod.lean");
    fs::write(
        &mod_file,
        "import Dep.Helper\nnamespace PhasePkg\ntheorem thm1 : depHelperVal = 1 := rfl\ntheorem thm2 : 2 + 2 = 4 := rfl\nend PhasePkg\n",
    )?;

    let cache_dir = tmp_dir.join("cache");
    let mut store = TurboStore::open(Some(&cache_dir))?;
    let Ok((_ev, lean_bin)) = crate::pack::resolve_server_lean_env_and_bin(&store, toolchain, "")
    else {
        eprintln!("skipping the toolchain cell at {}:{}: no Lean toolchain", file!(), line!());
        let _ = fs::remove_dir_all(&tmp_dir);
        return Ok(());
    };
    if !lean_bin.exists() && Command::new(&lean_bin).arg("--version").output().is_err() {
        eprintln!("skipping the toolchain cell at {}:{}: no working Lean binary", file!(), line!());
        let _ = fs::remove_dir_all(&tmp_dir);
        return Ok(());
    }
    crate::module_builder::reset_lake_inputs_tag_memo();
    crate::lake_build::run_build_command(
        &mut store,
        false,
        Vec::new(),
        proj.clone(),
        "trusted".to_string(),
        0,
        false,
    )?;

    let check_t0 = Instant::now();
    let mut cold_store = TurboStore::open(Some(&tmp_dir.join("cold_cache")))?;
    let decl_json = evaluate_check_command_value(
        &mut cold_store,
        mod_file.clone(),
        Some("PhasePkg.thm1".to_string()),
        proj.clone(),
    )?;
    let caller_wall_ms = check_t0.elapsed().as_secs_f64() * 1000.0;
    let pt = decl_json
        .get("phase_timings")
        .context("missing phase_timings in check --decl output")?;
    let wall_ms = pt["wall_ms"].as_f64().context("missing wall_ms")?;
    let phase_sum_ms = pt["phase_sum_ms"]
        .as_f64()
        .context("missing phase_sum_ms")?;
    let phase_covered_ms = pt["phase_covered_ms"]
        .as_f64()
        .context("missing phase_covered_ms")?;
    let phase_overlap_ms = pt["phase_overlap_ms"]
        .as_f64()
        .context("missing phase_overlap_ms")?;
    let coverage_ratio = pt["coverage_ratio"]
        .as_f64()
        .context("missing coverage_ratio")?;
    let elapsed_ms = decl_json["elapsed_ms"]
        .as_f64()
        .context("missing elapsed_ms")?;

    assert!(
        elapsed_ms >= caller_wall_ms * 0.90,
        "elapsed_ms ({elapsed_ms}) must cover >= 90% of caller wall ({caller_wall_ms})"
    );
    assert!(
        phase_covered_ms >= wall_ms * 0.90 && coverage_ratio >= 0.90,
        "phase_covered_ms ({phase_covered_ms}) / wall_ms ({wall_ms}) = {coverage_ratio} must be >= 0.90 (pt={pt})"
    );
    assert!(
        phase_covered_ms >= caller_wall_ms * 0.90,
        "phase_covered_ms ({phase_covered_ms}) must cover >= 90% of caller wall ({caller_wall_ms})"
    );
    assert!(
        (phase_sum_ms - phase_covered_ms - phase_overlap_ms).abs() < 0.05,
        "phase_sum_ms ({phase_sum_ms}) must equal phase_covered_ms ({phase_covered_ms}) + phase_overlap_ms ({phase_overlap_ms})"
    );
    assert!(
        pt["phases_ms"]["import_refresh"].as_f64().unwrap_or(0.0) > 0.0,
        "cold check must record import_refresh phase: {pt}"
    );
    assert!(
        pt["phases_ms"]["identity_probe"].as_f64().unwrap_or(0.0) > 0.0,
        "check --decl must record identity_probe phase: {pt}"
    );
    assert!(
        pt["phases_ms"].get("cas_lookup").and_then(|v| v.as_f64()).is_some(),
        "cold check --decl cache miss must record cas_lookup phase: {pt}"
    );
    assert!(
        pt["phases_ms"]["elaboration"].as_f64().unwrap_or(0.0) > 0.0,
        "cold check --decl must record elaboration phase: {pt}"
    );

    // Warm cache hit early return on --decl must also report >= 90% wall coverage and cas_lookup
    let warm_decl_t0 = Instant::now();
    let warm_decl_json = evaluate_check_command_value(
        &mut cold_store,
        mod_file.clone(),
        Some("PhasePkg.thm1".to_string()),
        proj.clone(),
    )?;
    let warm_decl_caller_ms = warm_decl_t0.elapsed().as_secs_f64() * 1000.0;
    assert_eq!(warm_decl_json["status"].as_str(), Some("theorem_cache_hit"));
    let warm_pt = warm_decl_json
        .get("phase_timings")
        .context("missing phase_timings on warm check --decl cache hit")?;
    let warm_covered_ms = warm_pt["phase_covered_ms"]
        .as_f64()
        .context("missing warm phase_covered_ms")?;
    let warm_ratio = warm_pt["coverage_ratio"]
        .as_f64()
        .context("missing warm coverage_ratio")?;
    assert!(
        warm_ratio >= 0.90 && warm_covered_ms >= warm_decl_caller_ms * 0.90,
        "warm check --decl cache hit coverage ({warm_covered_ms} ms / {warm_decl_caller_ms} ms, ratio={warm_ratio}) must be >= 0.90: {warm_pt}"
    );
    assert!(
        warm_pt["phases_ms"].get("cas_lookup").and_then(|v| v.as_f64()).is_some(),
        "warm check --decl cache hit must record cas_lookup: {warm_pt}"
    );

    let file_t0 = Instant::now();
    let mut cold_file_store = TurboStore::open(Some(&tmp_dir.join("cold_file_cache")))?;
    let file_json =
        evaluate_check_command_value(&mut cold_file_store, mod_file.clone(), None, proj.clone())?;
    let file_caller_wall_ms = file_t0.elapsed().as_secs_f64() * 1000.0;
    let file_pt = file_json
        .get("phase_timings")
        .context("missing phase_timings in single-file check output")?;
    let file_covered_ms = file_pt["phase_covered_ms"]
        .as_f64()
        .context("missing file phase_covered_ms")?;
    let file_ratio = file_pt["coverage_ratio"]
        .as_f64()
        .context("missing file coverage_ratio")?;
    assert!(
        file_ratio >= 0.90 && file_covered_ms >= file_caller_wall_ms * 0.90,
        "file check phase coverage ({file_covered_ms} ms / {file_caller_wall_ms} ms, ratio={file_ratio}) must be >= 0.90: {file_pt}"
    );

    // Warm single-file early return (`all_shards_cached`) must report >= 90% wall coverage
    let warm_file_t0 = Instant::now();
    let warm_file_json =
        evaluate_check_command_value(&mut cold_file_store, mod_file.clone(), None, proj.clone())?;
    let warm_file_caller_ms = warm_file_t0.elapsed().as_secs_f64() * 1000.0;
    assert_eq!(warm_file_json["status"].as_str(), Some("all_shards_cached"));
    let warm_file_pt = warm_file_json
        .get("phase_timings")
        .context("missing phase_timings on warm single-file check")?;
    let warm_file_covered = warm_file_pt["phase_covered_ms"]
        .as_f64()
        .context("missing warm file phase_covered_ms")?;
    let warm_file_ratio = warm_file_pt["coverage_ratio"]
        .as_f64()
        .context("missing warm file coverage_ratio")?;
    assert!(
        warm_file_ratio >= 0.90 && warm_file_covered >= warm_file_caller_ms * 0.90,
        "warm single-file check coverage ({warm_file_covered} ms / {warm_file_caller_ms} ms, ratio={warm_file_ratio}) must be >= 0.90: {warm_file_pt}"
    );

    // `--allow-sorry` single-file modulo-sorry early return must record elaboration and >= 90% wall coverage
    let sorry_file = proj.join("SorryMod.lean");
    fs::write(
        &sorry_file,
        "import Dep.Helper\nnamespace PhasePkg\ntheorem sorry_thm : depHelperVal = 1 := by sorry\nend PhasePkg\n",
    )?;
    let sorry_file_t0 = Instant::now();
    let sorry_file_json = crate::check::run_check_command_inner(
        &mut cold_file_store,
        true,
        false,
        false,
        false,
        sorry_file.clone(),
        None,
        proj.clone(),
        None,
        true,
        None,
        true,
    )?;
    let sorry_file_caller_ms = sorry_file_t0.elapsed().as_secs_f64() * 1000.0;
    let sorry_file_pt = sorry_file_json
        .get("phase_timings")
        .context("missing phase_timings in allow-sorry file check")?;
    let sorry_file_covered = sorry_file_pt["phase_covered_ms"]
        .as_f64()
        .context("missing allow-sorry file phase_covered_ms")?;
    let sorry_file_ratio = sorry_file_pt["coverage_ratio"]
        .as_f64()
        .context("missing allow-sorry file coverage_ratio")?;
    assert!(
        sorry_file_pt["phases_ms"]["elaboration"].as_f64().unwrap_or(0.0) > 0.0,
        "allow-sorry file check must record elaboration phase: {sorry_file_pt}"
    );
    assert!(
        sorry_file_ratio >= 0.90 && sorry_file_covered >= sorry_file_caller_ms * 0.90,
        "allow-sorry file check coverage ({sorry_file_covered} ms / {sorry_file_caller_ms} ms, ratio={sorry_file_ratio}) must be >= 0.90: {sorry_file_pt}"
    );
    let _ = fs::remove_file(&sorry_file);

    // Process-visible CLI boundary: `turbo-lean --json check` on a fresh cold cache directory
    // must cover >= 90% of its own reported `wall_ms` (which starts at process entry before
    // `TurboStore::open` and config loading) and record `cas_lookup` on a cold miss.
    if let Ok(exe) = std::env::current_exe() {
        let bin_candidate = exe
            .parent()
            .and_then(|p| p.parent())
            .map(|p| p.join("turbo-lean"))
            .filter(|b| b.is_file());
        if let Some(bin) = bin_candidate {
            let cli_cache = tmp_dir.join("cli_cold_cache");
            let cli_out = Command::new(&bin)
                .env("TURBO_LEAN_NO_DAEMON", "1")
                .arg("--cache-dir")
                .arg(&cli_cache)
                .args(["--json", "check"])
                .arg(&mod_file)
                .args(["--decl", "PhasePkg.thm1", "--project-dir"])
                .arg(&proj)
                .output()?;
            assert!(
                cli_out.status.success(),
                "CLI check failed: stdout={} stderr={}",
                String::from_utf8_lossy(&cli_out.stdout),
                String::from_utf8_lossy(&cli_out.stderr)
            );
            let cli_json: serde_json::Value = serde_json::from_slice(&cli_out.stdout)?;
            let cli_pt = cli_json
                .get("phase_timings")
                .context("missing phase_timings in CLI --json check output")?;
            let cli_ratio = cli_pt["coverage_ratio"]
                .as_f64()
                .context("missing CLI coverage_ratio")?;
            assert!(
                cli_ratio >= 0.90,
                "CLI check coverage_ratio ({cli_ratio}) must be >= 0.90: {cli_pt}"
            );
            assert!(
                cli_pt["phases_ms"].get("cli_startup").and_then(|v| v.as_f64()).is_some(),
                "CLI check must record cli_startup phase from process entry: {cli_pt}"
            );
            assert!(
                cli_pt["phases_ms"].get("cas_lookup").and_then(|v| v.as_f64()).is_some(),
                "CLI cold check --decl must record cas_lookup: {cli_pt}"
            );
        }
    }

    let _ = fs::remove_dir_all(&tmp_dir);
    Ok(())
}

#[test]
fn static_preflight_refuses_bad_lakefile_and_unknown_decl_with_suggestions() {
    let dir =
        session_fixture_root().join(format!("turbo_preflight_{}", crate::pack::next_tmp_id()));
    fs::create_dir_all(dir.join("P")).unwrap();
    for (name, text) in [
        ("lean-toolchain", "leanprover/lean4:v4.36.0\n"),
        ("P/Base.lean", "theorem base_thm : True := trivial\n"),
        ("P/Main.lean", "import P.Base\nnamespace Chapter2\ntheorem Nat.add_comm' : True := trivial\n\
          end Chapter2\nnamespace List\ntheorem canonicalize_idempotent : True := trivial\nend List\n"),
    ] {
        fs::write(dir.join(name), text).unwrap();
    }
    let file = Path::new("P/Main.lean");
    // No lakefile: a standalone file is never refused for its config. A declaration of a
    // workspace import is resolved there later, never refused here.
    for decl in [None, Some("canonicalize_idempotent"), Some("base_thm")] {
        check_static_preflight(file, &dir, decl).unwrap();
    }
    let miss = |decl| {
        check_static_preflight(file, &dir, decl)
            .unwrap_err()
            .to_string()
    };
    let err = miss(Some("Cedar.Data.List.canonicalize_idempotent"));
    assert!(err.contains("not found in P/Main.lean"), "{err}");
    assert!(
        err.contains("did you mean `List.canonicalize_idempotent`?"),
        "{err}"
    );
    assert!(miss(Some("Nat.add_comm'")).contains("did you mean `Chapter2.Nat.add_comm'`?"));
    assert!(miss(Some("canonicalise_idempotent")).contains("`List.canonicalize_idempotent`"));
    assert!(!miss(Some("unrelated_lemma_name")).contains("did you mean"));

    fs::write(
        dir.join("lakefile.lean"),
        "import Lake\nopen Lake DSL\npackage p\nmeta if get_config? env = some \"dev\" then\n  require foo from git \"https://example.invalid/foo\"\nlean_lib P\n",
    )
    .unwrap();
    let started = Instant::now();
    let err = miss(None);
    assert!(
        err.contains("Failed to resolve Lean options and workspace"),
        "{err}"
    );
    assert!(started.elapsed() < std::time::Duration::from_secs(1));
    let _ = fs::remove_dir_all(&dir);
}

/// The sharded modulo-sorry arm's lines count every miss and name each class that verified
/// beside the clean one, and each cell's outcome rule reads what its words say: a degrade
/// that skipped a clean verify reads skipped_degraded, an uncertified verify reads partial,
/// a policy verify alone reads (false, not_due), and clean verifies alone read stored. Each
/// cell gives the facts the arm has (the class counts and its degrade binding, with every
/// clean receipt one the next run's lookup serves) and reads both the clean word and the
/// outcome from them, the way the arm derives both, so a drift between the word and the
/// outcome shows in a cell. The degraded cell with no clean verify pins that the word says
/// "NOT persisted" only when the degrade skipped a clean mint. A clean receipt the lookup
/// cannot serve has its own cell
/// (`sharded_modulo_arm_reads_partial_for_a_clean_receipt_with_no_kernel_type_hash`).
#[test]
fn sharded_lines_count_every_class_beside_clean_ones() {
    use super::single_file::{sharded_clean_word, sharded_miss_words, sharded_receipts_outcome};
    use ReceiptsPersistence::{NotDue, Partial, SkippedDegraded, Stored};
    const UNCERT: &str = "verified, not certified (the strict check reached no verdict)";
    let cells: [(usize, usize, usize, bool, &str, String, (bool, ReceiptsPersistence)); 8] = [
        (2, 0, 0, false, "cached", "2 misses cached".to_string(), (true, Stored)),
        (
            2,
            0,
            1,
            false,
            "cached",
            "3 misses (2 cached, 1 verified, not stored (policy))".to_string(),
            (false, NotDue),
        ),
        (
            0,
            0,
            1,
            false,
            "cached",
            "1 misses (0 cached, 1 verified, not stored (policy))".to_string(),
            (false, NotDue),
        ),
        (
            1,
            0,
            2,
            true,
            "NOT persisted",
            "3 misses (1 NOT persisted, 2 verified, not stored (policy))".to_string(),
            (false, SkippedDegraded),
        ),
        (
            0,
            1,
            0,
            false,
            "cached",
            format!("1 misses (0 cached, 1 {UNCERT})"),
            (false, Partial),
        ),
        (
            1,
            1,
            1,
            false,
            "cached",
            format!("3 misses (1 cached, 1 {UNCERT}, 1 verified, not stored (policy))"),
            (false, Partial),
        ),
        (
            1,
            1,
            0,
            true,
            "NOT persisted",
            format!("2 misses (1 NOT persisted, 1 {UNCERT})"),
            (false, SkippedDegraded),
        ),
        (
            0,
            1,
            0,
            true,
            "cached",
            format!("1 misses (0 cached, 1 {UNCERT})"),
            (false, Partial),
        ),
    ];
    for (clean, uncertified, policy, degraded, want_word, want_line, want_outcome) in cells {
        let word = sharded_clean_word(degraded, clean);
        assert_eq!(
            word, want_word,
            "clean={clean} uncertified={uncertified} policy={policy} degraded={degraded}"
        );
        assert_eq!(
            sharded_miss_words(clean, uncertified, policy, word),
            want_line,
            "clean={clean} uncertified={uncertified} policy={policy} word={word}"
        );
        assert_eq!(
            sharded_receipts_outcome(clean, uncertified, policy, degraded, false),
            want_outcome,
            "clean={clean} uncertified={uncertified} policy={policy} degraded={degraded}"
        );
    }
}

/// The pure rules behind the crashed-strict class, without a toolchain. The reply predicate
/// reads a strict check that crashed, timed out or failed its import as no verdict, and a
/// finished rejection as a verdict (so its modulo pass stays a policy verify: a clean-text
/// shard that depends on a sorry upstream). The three-class rule reads one uncertified
/// verify as `partial`, where the two-class core reads it as the policy pairing, and the
/// directory fold absorbs that summary as a shortfall, never as a policy-gated file. It
/// does not run `check_single_file`, so it does not pin the sharded arm's wiring: setting
/// the flag from the strict reply, counting a verify as uncertified only when it used no
/// sorry, and deriving the policy count. No fixture here makes a strict check crash.
#[test]
fn a_crashed_strict_check_reads_not_certified_not_policy() {
    use super::directory::WholeRunsPersistence;
    use super::single_file::strict_reply_unfinished;
    use crate::zygote::ZygoteEvalReply;
    let finished_ok = ZygoteEvalReply {
        ok: true,
        import_ok: true,
        ..Default::default()
    };
    let finished_rejected = ZygoteEvalReply {
        ok: false,
        import_ok: true,
        ..Default::default()
    };
    let crashed = ZygoteEvalReply {
        import_ok: true,
        crashed: true,
        ..Default::default()
    };
    let timed_out = ZygoteEvalReply {
        import_ok: true,
        timed_out: true,
        ..Default::default()
    };
    let import_failed = ZygoteEvalReply {
        import_ok: false,
        ..Default::default()
    };
    assert!(!strict_reply_unfinished(&finished_ok));
    assert!(
        !strict_reply_unfinished(&finished_rejected),
        "a finished rejection is a verdict"
    );
    for reply in [&crashed, &timed_out, &import_failed] {
        assert!(strict_reply_unfinished(reply), "{reply:?}");
    }
    // The crashed-strict run: nothing clean, one uncertified verify. The rule it used to
    // fall under, the two-class one, read it as the policy pairing.
    assert_eq!(
        receipts_outcome_by_class(false, true, false),
        (false, ReceiptsPersistence::NotDue),
        "control: as a policy verify it read the policy signature"
    );
    let outcome = receipts_outcome_by_classes(false, true, false, false);
    assert_eq!(outcome, (false, ReceiptsPersistence::Partial));
    let mut out = serde_json::json!({});
    note_receipts_state(&mut out, outcome, None, Path::new("Crash.lean"));
    assert_receipts_fields(&out, false, "partial");
    let mut fold = WholeRunsPersistence::default();
    fold.absorb(&out);
    assert!(
        fold.any_partial && fold.policy_unpersisted == 0,
        "directory mode folds it as a shortfall, never as a policy-gated file"
    );
}

/// The alien `--emit-olean` arm publishes the deferred shards only on an accepted verdict:
/// a verdict that is an error (the alien verifier did not accept the module) fails the arm
/// and leaves no row under the alien engine key or the standard key, and an accepted one
/// publishes under the engine key alone, the control that the publish path is live. No
/// Lean toolchain or exporter is involved.
#[test]
fn alien_emit_publishes_deferred_shards_only_on_an_accepted_verdict() -> Result<()> {
    // The session root binds before the env lock: its first use takes the lock.
    let fixture_root = session_fixture_root();
    let _guard = crate::pack::tests::env_test_lock()
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let dir = fixture_root.join(format!(
        "turbo_alien_emit_{}_{}",
        std::process::id(),
        pack::next_tmp_id()
    ));
    let _ = fs::remove_dir_all(&dir);
    let mut store = TurboStore::open(Some(&dir.join("store")))?;
    let toolchain = "leanprover/lean4:v4.36.0";
    let deferral = |engine_key: &str,
                    standard_key: &str|
     -> Result<single_file::DeferredShardPublish> {
        Ok(single_file::DeferredShardPublish {
            engine_key: engine_key.to_string(),
            standard_key: standard_key.to_string(),
            decl_name: "Alien.thm".to_string(),
            receipt: make_attested_shard_receipt_bytes(
                "Alien.thm",
                "prefix",
                "stmt",
                "proof",
                db::now_unix(),
                None,
            )?,
            dur_ms: 1,
        })
    };

    let mut rejected = vec![deferral("alien-key-rejected", "standard-key-rejected")?];
    let err = publish_deferred_after_alien_verdict(
        &mut store,
        toolchain,
        &mut rejected,
        Err(anyhow::anyhow!("planted: the alien verifier did not accept the module")),
    )
    .expect_err("a verdict that is an error fails the arm");
    assert!(format!("{err:#}").contains("planted"), "{err:#}");
    assert!(!store.has_theorem_shard("alien-key-rejected"));
    assert!(!store.has_theorem_shard("standard-key-rejected"));

    let mut accepted = vec![deferral("alien-key-accepted", "standard-key-accepted")?];
    publish_deferred_after_alien_verdict(
        &mut store,
        toolchain,
        &mut accepted,
        Ok(AlienEmitOutcome::Accepted),
    )?;
    assert!(
        store.has_theorem_shard("alien-key-accepted"),
        "control: an accepted verdict publishes under the engine key"
    );
    assert!(!store.has_theorem_shard("standard-key-accepted"));
    assert!(accepted.is_empty(), "the publish takes the deferral");

    // The shared publish every engine arm calls: the ConLeche arm's fallback publishes the
    // whole deferral under the Standard keys and none under the declined engine keys, and
    // its accepted arm the reverse; either way the deferral is taken whole, and an empty
    // one publishes nothing.
    let mut fallback = vec![
        deferral("engine-key-fallback-1", "standard-key-fallback-1")?,
        deferral("engine-key-fallback-2", "standard-key-fallback-2")?,
    ];
    publish_deferred(&mut store, toolchain, &mut fallback, DeferredKey::Standard)?;
    assert!(fallback.is_empty(), "the publish takes the whole deferral");
    for i in 1..=2 {
        assert!(store.has_theorem_shard(&format!("standard-key-fallback-{i}")));
        assert!(!store.has_theorem_shard(&format!("engine-key-fallback-{i}")));
    }
    let mut con_leche = vec![deferral("engine-key-con-leche", "standard-key-con-leche")?];
    publish_deferred(&mut store, toolchain, &mut con_leche, DeferredKey::Engine)?;
    assert!(con_leche.is_empty());
    assert!(store.has_theorem_shard("engine-key-con-leche"));
    assert!(!store.has_theorem_shard("standard-key-con-leche"));
    let mut none: Vec<single_file::DeferredShardPublish> = Vec::new();
    publish_deferred(&mut store, toolchain, &mut none, DeferredKey::Engine)?;
    drop(store);
    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

/// The directory's cross-file batch goes remote only with a resolved search path and no
/// marked key: the resolver's sentinel keeps it local (the server would refuse it after a
/// round trip), a degrade decides first, and a healthy run sends to the configured remote.
#[test]
fn directory_remote_declines_the_search_path_sentinel() {
    use super::directory::{directory_remote, DirectoryRemote};
    let sentinel = crate::module_builder::INVALID_LEAN_PATH_SENTINEL;
    let resolved = "/proj/.lake/build/lib/lean";
    let url = "http://127.0.0.1:1";
    assert_eq!(
        directory_remote(Some(url), false, sentinel),
        DirectoryRemote::DeclinedForSearchPath
    );
    assert_eq!(
        directory_remote(Some(url), true, sentinel),
        DirectoryRemote::DeclinedForDegrade,
        "a degrade decides first"
    );
    assert_eq!(
        directory_remote(Some(url), true, resolved),
        DirectoryRemote::DeclinedForDegrade
    );
    assert_eq!(
        directory_remote(Some(url), false, resolved),
        DirectoryRemote::Send(url),
        "control: a healthy run with a resolved path sends"
    );
    assert_eq!(
        directory_remote(None, false, sentinel),
        DirectoryRemote::NotConfigured
    );
}

/// The one invalid-search-path test every remote decline reads, covered with no toolchain:
/// the resolver's sentinel and any value carrying it read invalid, and a real search path
/// (empty included, a project with no lib dir) does not.
#[test]
fn is_invalid_lean_path_reads_the_sentinel_and_any_value_carrying_it() {
    let sentinel = crate::module_builder::INVALID_LEAN_PATH_SENTINEL;
    assert!(crate::module_builder::is_invalid_lean_path(sentinel));
    assert!(crate::module_builder::is_invalid_lean_path(&format!("/a/lib/lean:{sentinel}")));
    assert!(!crate::module_builder::is_invalid_lean_path("/a/lib/lean:/b/lib/lean"));
    assert!(!crate::module_builder::is_invalid_lean_path(""));
}

/// A search path that carries the sentinel inside a longer value (concatenated with real
/// entries) still declines: the decision reads the one invalid-path test, not equality with
/// the bare sentinel. Control: a resolved path with no NUL still sends.
#[test]
fn directory_remote_declines_a_search_path_carrying_the_sentinel() {
    use super::directory::{directory_remote, DirectoryRemote};
    let sentinel = crate::module_builder::INVALID_LEAN_PATH_SENTINEL;
    let url = "http://127.0.0.1:1";
    let carried = format!("/proj/.lake/build/lib/lean:{sentinel}");
    assert_eq!(
        directory_remote(Some(url), false, &carried),
        DirectoryRemote::DeclinedForSearchPath,
        "a value that carries the sentinel must decline like the bare sentinel"
    );
    assert_eq!(
        directory_remote(Some(url), false, "/proj/.lake/build/lib/lean"),
        DirectoryRemote::Send(url),
        "control: a resolved path sends"
    );
}

/// A kernel provenance for the remote-entrance tests. `digests` sets or clears every rev
/// and binary digest field, so a cell can stand for a non-standard engine that carries no
/// digest material at all.
fn test_kernel_prov(
    engine: crate::kernel::ResolvedKernelEngine,
    digests: bool,
) -> crate::kernel::KernelProvenance {
    let field = |v: &str| digests.then(|| v.to_string());
    crate::kernel::KernelProvenance {
        requested_engine: crate::kernel::KernelEngineSelection::Auto,
        kernel_engine: engine,
        lean_toolchain: "leanprover/lean4:v4.36.0".to_string(),
        con_leche_rev: field("rev"),
        con_leche_bin_digest: field(&"a".repeat(64)),
        alien_rev: field("rev"),
        alien_bin_digest: field(&"b".repeat(64)),
        fallback_reason: None,
        con_leche_bin_path: None,
        alien_bin_path: None,
        export: None,
    }
}

/// The one kernel rule every remote arm reads: only the standard kernel is served, by an
/// exhaustive engine match rather than by digest presence, so a non-standard engine with no
/// digest material declines too.
#[test]
fn remote_serves_only_the_standard_kernel() {
    use crate::kernel::ResolvedKernelEngine as E;
    assert!(remote_serves_kernel(&test_kernel_prov(E::Standard, true)), "control: standard");
    assert!(remote_serves_kernel(&test_kernel_prov(E::Standard, false)), "control: standard");
    for engine in [E::ConLeche, E::Both, E::Alien, E::BothAlien] {
        for digests in [true, false] {
            assert!(
                !remote_serves_kernel(&test_kernel_prov(engine, digests)),
                "{engine:?} (digest fields set: {digests}) must decline"
            );
        }
    }
}

/// The run's one kernel decision about its remote, on the `--emit-olean` + ConLeche +
/// configured-remote shape. Such a run keys its shards with the con-leche digest, so a
/// remote verify would publish attested rows under con-leche keys before the engine's
/// verdict, rows no fallback can take back. The decision drops the remote, so every arm
/// downstream sees none: the file and `--decl` entrances read `NotConfigured`, and so does
/// the directory decision, which is what keeps the directory's build shortcut, fast paths
/// and warm (their gates read `remote_http.is_none()`) and gives its sub-runs no remote to
/// decline again. A standard-kernel run keeps its remote (the control).
#[test]
fn remote_for_kernel_drops_the_remote_before_any_arm() {
    use super::directory::{directory_remote, DirectoryRemote};
    use crate::kernel::ResolvedKernelEngine as E;
    let url = "http://127.0.0.1:1";
    let resolved = "/proj/.lake/build/lib/lean";
    let subject = Path::new("A.lean");
    let con_leche = test_kernel_prov(E::ConLeche, true);
    let standard = test_kernel_prov(E::Standard, true);
    // The premise: the ConLeche run's keys are not the standard ones.
    let split = split_lean_source("theorem entrance_thm : True := trivial\n", &[]);
    let tc = "leanprover/lean4:v4.36.0";
    let key = |p: &crate::kernel::KernelProvenance| {
        crate::lake_build::compute_shard_key_with_args(
            tc,
            &split.shards[0],
            &[],
            p.shard_cache_digest().as_deref(),
        )
    };
    assert_ne!(key(&con_leche), key(&standard), "fixture: engine keys differ");
    let declined = remote_for_kernel(Some(url.to_string()), &con_leche, subject);
    assert_eq!(declined, None, "the ConLeche run has no remote after the decision");
    assert_eq!(
        remote_entrance(declined.as_deref(), false),
        RemoteEntrance::NotConfigured,
        "the file and --decl entrances see no remote"
    );
    assert_eq!(
        directory_remote(declined.as_deref(), false, resolved),
        DirectoryRemote::NotConfigured,
        "the directory sees no remote, so its no-remote gates hold"
    );
    for engine in [E::Both, E::Alien, E::BothAlien] {
        assert_eq!(
            remote_for_kernel(Some(url.to_string()), &test_kernel_prov(engine, true), subject),
            None,
            "{engine:?}"
        );
    }
    assert_eq!(remote_for_kernel(None, &con_leche, subject), None);
    let kept = remote_for_kernel(Some(url.to_string()), &standard, subject);
    assert_eq!(kept.as_deref(), Some(url), "control: the standard kernel keeps its remote");
    assert_eq!(remote_entrance(kept.as_deref(), false), RemoteEntrance::Send(url));
    assert_eq!(
        remote_entrance(kept.as_deref(), true),
        RemoteEntrance::DeclinedForDegrade,
        "the entrance keeps its degrade duty"
    );
    assert_eq!(
        remote_entrance(kept.as_deref(), false).announce(subject, None),
        Some(url)
    );
}

/// A strict reply that passes while reporting a sorry never certifies a decl: `ok` alone is
/// not proof of no sorry, so it reads as a refusal for sorry, the modulo run follows, and
/// the answer is `verified_modulo_sorry` with the sorry found, never stored. Controls: a
/// clean pass is a pass; the other outcomes read as before.
#[test]
fn allow_sorry_strict_outcome_reads_a_reported_sorry() {
    use super::single_decl::{allow_sorry_decl_answer, strict_outcome_of_reply, ModuloOutcome as M, StrictOutcome as S};
    use crate::zygote::ZygoteEvalReply;
    let reply = |ok: bool| ZygoteEvalReply { ok, import_ok: true, ..Default::default() };
    assert_eq!(strict_outcome_of_reply(&reply(true), true), S::Passed, "control: a clean pass");
    let names = ZygoteEvalReply { used_sorry: true, ..reply(true) };
    assert_eq!(strict_outcome_of_reply(&names, true), S::RefusedForSorry, "a pass that says it used a sorry");
    let lists = ZygoteEvalReply { sorry_decls: vec!["lemma_s".to_string()], ..reply(true) };
    assert_eq!(strict_outcome_of_reply(&lists, true), S::RefusedForSorry, "a pass that lists a sorry decl");
    let answer = allow_sorry_decl_answer(S::RefusedForSorry, M::Passed { sorry: false }, true);
    assert!(answer.used_sorry && !answer.stored, "the reported sorry is found and nothing is stored: {answer:?}");
    assert_eq!(answer.status, "verified_modulo_sorry");
    assert_eq!(
        strict_outcome_of_reply(&ZygoteEvalReply { timed_out: true, ..reply(false) }, false),
        S::TimedOut
    );
    assert_eq!(
        strict_outcome_of_reply(&ZygoteEvalReply { import_ok: false, ..reply(false) }, false),
        S::Unfinished
    );
    assert_eq!(strict_outcome_of_reply(&reply(false), false), S::RefusedOther, "a refusal with no sorry lines");
}

/// The two entrances name a strict check's sorry holders alike: for the same names from the
/// strict check and the run of record, every holder the decl arm names the file arm names,
/// and the file arm also names the shard. Before, the file arm dropped the strict check's
/// names and blamed the shard alone.
#[test]
fn allow_sorry_entrances_name_the_strict_checks_holders_alike() {
    use super::single_decl::allow_sorry_sorry_holders;
    use super::single_file::fold_shard_sorry_holders;
    let names = |v: &[&str]| v.iter().map(|s| s.to_string()).collect::<Vec<_>>();
    // (strict named, run of record named)
    let rows: &[(&[&str], &[&str])] = &[
        (&["Mod.lemS"], &[]),
        (&["Mod.lemS"], &["Mod.lemT"]),
        (&[], &["Mod.lemT"]),
        (&[], &[]),
    ];
    for (strict, run) in rows {
        let decl = allow_sorry_sorry_holders("Mod.uses", true, &names(strict), names(run));
        let mut file = Vec::new();
        fold_shard_sorry_holders(&mut file, "Mod.uses", true, &names(strict), names(run));
        for holder in &decl {
            assert!(file.contains(holder), "`{holder}` is named by the decl arm, not the file arm: {file:?}");
        }
        assert!(file.iter().any(|n| n == "Mod.uses"), "the file arm names the shard: {file:?}");
    }
    let mut file = Vec::new();
    fold_shard_sorry_holders(&mut file, "Mod.uses", false, &names(&["Mod.lemS"]), Vec::new());
    assert!(file.is_empty(), "no sorry known: nothing named, the shard included: {file:?}");
    let mut file = names(&["Mod.lemS", "Mod.uses"]);
    fold_shard_sorry_holders(&mut file, "Mod.uses", true, &names(&["Mod.lemS"]), names(&["Mod.lemS"]));
    assert_eq!(file, names(&["Mod.lemS", "Mod.uses"]), "a fold adds no repeats");
}

/// A strict pass that names a sorry holder reads as a refusal for sorry, and the answer keeps
/// that name whatever the modulo route names: a modulo run that names none leaves the holder
/// named, never the target. The target is named only when no run named a holder. A strict
/// check that reached no verdict, or refused for another reason, attributes nothing.
#[test]
fn allow_sorry_decl_arm_keeps_the_strict_checks_attribution() {
    use super::single_decl::{
        allow_sorry_decl_answer, allow_sorry_sorry_holders, strict_outcome_of_reply, strict_sorry_holders,
        ModuloOutcome as M, StrictOutcome as S,
    };
    use crate::zygote::ZygoteEvalReply;
    let names = |v: &[&str]| v.iter().map(|s| s.to_string()).collect::<Vec<_>>();
    let strict_reply =
        ZygoteEvalReply { ok: true, import_ok: true, sorry_decls: names(&["Mod.lemS"]), ..Default::default() };
    let strict = strict_outcome_of_reply(&strict_reply, true);
    assert_eq!(strict, S::RefusedForSorry, "control: a pass that names a holder refuses for sorry");
    let answer = allow_sorry_decl_answer(strict, M::Passed { sorry: false }, true);
    assert!(answer.used_sorry, "control: the sorry is known: {answer:?}");
    let held = strict_sorry_holders(strict, Some(&strict_reply));
    assert_eq!(held, names(&["Mod.lemS"]), "the strict check's names are kept");
    assert_eq!(
        allow_sorry_sorry_holders("Mod.usesLemS", answer.used_sorry, &[], Vec::new()),
        names(&["Mod.usesLemS"]),
        "control: with the strict names dropped, the target is blamed"
    );
    // (used_sorry, strict named, reply named) -> holders named
    let rows: &[(bool, &[&str], &[&str], &[&str], &str)] = &[
        (true, &["Mod.lemS"], &[], &["Mod.lemS"], "the modulo run names none: the strict holder, not the target"),
        (true, &["Mod.lemS"], &["Mod.lemT"], &["Mod.lemS", "Mod.lemT"], "both runs' holders"),
        (true, &["Mod.lemS"], &["Mod.lemS"], &["Mod.lemS"], "a holder both runs name, once"),
        (true, &[], &[], &["Mod.usesLemS"], "no run named a holder: the target"),
        (true, &[], &["Mod.lemT"], &["Mod.lemT"], "the modulo run's holder"),
        (false, &[], &[], &[], "no sorry is known: none named"),
    ];
    for (used_sorry, strict_named, reply_named, want, why) in rows {
        assert_eq!(
            allow_sorry_sorry_holders("Mod.usesLemS", *used_sorry, &names(strict_named), names(reply_named)),
            names(want),
            "{why}"
        );
    }
    for strict in [S::Passed, S::Unfinished, S::RefusedOther, S::TimedOut, S::NotRunOwnSorry] {
        assert!(strict_sorry_holders(strict, Some(&strict_reply)).is_empty(), "{strict:?} attributes nothing");
    }
    assert!(strict_sorry_holders(S::RefusedForSorry, None).is_empty(), "no reply names nothing");
}

/// An explicit request timeout `T` bounds the file's first-run time, excluding follow-up
/// time. A shard's first run counts from the file's start moved later by what follow-ups
/// spent, so: after a sibling's strict refusal at `0.6T` and its modulo follow-up of `0.6T`,
/// a later shard still gets `0.4T` (counted from the file's start alone it would read `0`, a
/// deadline already past, and fail a file that checks); and after first runs of `1.1T` with
/// no follow-ups, a shard gets `0` (counted from its own start it would get the whole `T`
/// again, and nothing would bound the file).
#[test]
fn allow_sorry_file_arm_bounds_the_files_first_runs_excluding_followups() {
    use super::single_file::shard_first_run_clock;
    use std::time::{Duration, Instant};
    let t_ms = 60_000u64;
    let _timeout = crate::zygote::McpTimeoutGuard::new(Some(t_ms));
    let ms = |m: u64| Duration::from_millis(m);
    let back = |m: u64| Instant::now().checked_sub(ms(m)).expect("an instant in the past");
    let budget = |file_start: Instant, followup_spent: Duration| {
        crate::zygote::remaining_timeout_ms(None, shard_first_run_clock(file_start, followup_spent))
    };

    // A sibling refused at 0.6T and its follow-up took 0.6T: the later shard keeps 0.4T.
    let file_start = back(12 * t_ms / 10);
    assert_eq!(
        crate::zygote::remaining_timeout_ms(None, file_start),
        0,
        "control: a budget counted from the file's start alone is spent"
    );
    let after_followup = budget(file_start, ms(6 * t_ms / 10));
    assert!(
        after_followup > 4 * t_ms / 10 - 5_000 && after_followup <= 4 * t_ms / 10,
        "no shard pays for a sibling's follow-up: {after_followup}"
    );

    // First runs of 1.1T and no follow-ups: the file's limit is spent.
    assert_eq!(budget(back(11 * t_ms / 10), Duration::ZERO), 0, "T bounds the file's first runs");

    // Partway: first runs of 0.25T leave 0.75T, follow-ups or not.
    let partway = budget(back(t_ms), ms(3 * t_ms / 4));
    assert!(
        partway > 3 * t_ms / 4 - 5_000 && partway <= 3 * t_ms / 4,
        "the first runs' own time is charged: {partway}"
    );

    // A clock never reads later than now.
    assert!(shard_first_run_clock(back(1_000), ms(30_000)) <= Instant::now());
}

/// A strict timeout's cause comes from the budget the check was given and the full request
/// budget, both read before the run. A shard given less ran on what the file's time limit
/// left it, so its timeout is the limit's even when the worker answered just before the
/// deadline; only a shard given the full budget timed out on its own.
#[test]
fn allow_sorry_file_arm_names_a_strict_timeouts_cause_from_its_given_budget() {
    use super::single_file::shard_strict_timeout_cause;
    assert_eq!(shard_strict_timeout_cause(3, 0, 60_000), "file time limit exhausted after 3 shards");
    assert_eq!(
        shard_strict_timeout_cause(3, 2_000, 60_000),
        "the file time limit left the strict check 2000 ms of a 60000 ms request after 3 shards",
        "a shard given little ran on the file's limit"
    );
    assert_eq!(
        shard_strict_timeout_cause(3, 60_000, 60_000),
        "the strict check timed out on its own budget"
    );
}

/// A shard's modulo run counts from the file's first-run clock when it is the shard's first
/// run (no strict run came first: the shard's own text holds a sorry), and from its own start,
/// on a full budget of its own, when it follows a strict run.
#[test]
fn allow_sorry_file_arm_modulo_run_counts_from_the_first_run_clock_or_its_own() {
    use super::single_file::{shard_first_run_clock, shard_modulo_clock_and_budget, ShardStrict as S};
    use std::time::{Duration, Instant};
    let t_ms = 60_000u64;
    let _timeout = crate::zygote::McpTimeoutGuard::new(Some(t_ms));
    let file_start = Instant::now()
        .checked_sub(Duration::from_millis(12 * t_ms / 10))
        .expect("an instant in the past");
    let first_run_clock = shard_first_run_clock(file_start, Duration::from_millis(6 * t_ms / 10));
    let (clock, budget) = shard_modulo_clock_and_budget(S::NotRun, first_run_clock);
    assert_eq!(clock, first_run_clock, "no strict run: the modulo run is the shard's first");
    assert!(
        budget > 4 * t_ms / 10 - 5_000 && budget <= 4 * t_ms / 10,
        "no strict run: what the file's first runs left, {budget}"
    );
    for strict in [S::Passed, S::RefusedForSorry, S::NoVerdict] {
        let before = Instant::now();
        let (clock, budget) = shard_modulo_clock_and_budget(strict, first_run_clock);
        assert!(clock >= before, "{strict:?}: a follow-up starts its own clock");
        assert!(
            budget > t_ms - 5_000 && budget <= t_ms,
            "{strict:?}: a follow-up gets a full budget of its own, {budget}"
        );
    }
}

/// The `--allow-sorry` file arm's decision table: what the strict check settled, which
/// budget the shard's modulo run gets, and where a modulo pass is counted. The strict
/// outcome comes from the decl arm's reading of the reply (its own table is
/// `allow_sorry_strict_outcome_reads_a_reported_sorry`), so the two entrances read a reply
/// the same way; the file arm adds only the text the check ran on. A pass on the cone
/// certifies the judged text (a certifiable shard's pass is stored; the integration cell
/// below covers that). A sorry-caused refusal is sorry in the closure on either text, so
/// the sorry keeps its attribution; any other refusal of the cone check is no verdict on
/// the shard, so the shard's own modulo run decides, on a budget of its own, and the verify
/// is never stored and never a new failure.
#[test]
fn allow_sorry_file_arm_decision_table() {
    use super::single_decl::StrictOutcome as O;
    use super::single_file::{
        shard_modulo_on_own_budget, shard_modulo_pass_class, shard_strict_fails_the_check, shard_strict_outcome,
        ShardModuloClass as C, ShardStrict as S,
    };
    // (the decl arm's outcome, on_cone) -> the shard's outcome
    let outcomes: &[((Option<O>, bool), S, &str)] = &[
        ((None, false), S::NotRun, "the shard's own sorry: no strict run"),
        ((None, true), S::NotRun, "the shard's own sorry, cone-predicated"),
        ((Some(O::Passed), false), S::Passed, "a pass on the shard's own text"),
        ((Some(O::Passed), true), S::Passed, "a pass on the cone certifies the judged text"),
        ((Some(O::RefusedForSorry), false), S::RefusedForSorry, "a sorry-caused refusal, or a pass that reports a sorry"),
        ((Some(O::RefusedForSorry), true), S::RefusedForSorry, "on the cone too: the cone is part of the closure"),
        ((Some(O::RefusedOther), false), S::RefusedForSorry, "a refusal on the shard's own text is sorry in the closure"),
        ((Some(O::RefusedOther), true), S::NoVerdict, "any other refusal of the cone check is no verdict on the shard"),
        ((Some(O::Unfinished), false), S::NoVerdict, "an unfinished check"),
        ((Some(O::Unfinished), true), S::NoVerdict, "an unfinished cone check"),
        ((Some(O::TimedOut), false), S::TimedOut, "a timed-out check"),
        ((Some(O::TimedOut), true), S::TimedOut, "a timed-out cone check"),
    ];
    for ((strict, on_cone), want, why) in outcomes {
        assert_eq!(shard_strict_outcome(*strict, *on_cone), *want, "{why}");
    }
    // A timeout fails the check, as the decl arm's does: a modulo run after it would start on
    // a fresh budget, so the file would lose its time limit. Nothing else ends it here.
    for strict in [S::NotRun, S::Passed, S::RefusedForSorry, S::NoVerdict, S::TimedOut] {
        assert_eq!(
            shard_strict_fails_the_check(strict),
            strict == S::TimedOut,
            "{strict:?}"
        );
    }
    assert!(
        !shard_modulo_on_own_budget(S::NotRun),
        "no strict run came first: the file's first-run clock"
    );
    for strict in [S::RefusedForSorry, S::NoVerdict] {
        assert!(shard_modulo_on_own_budget(strict), "{strict:?}: a post-strict modulo run has its own budget");
    }
    // (strict, certifiable, modulo named a sorry) -> class
    let classes: &[(S, bool, bool, C, &str)] = &[
        (S::NotRun, true, false, C::PolicySorry, "the shard's own sorry, unnamed by the reply"),
        (S::NotRun, false, true, C::PolicySorry, "the shard's own sorry"),
        (S::RefusedForSorry, true, false, C::PolicySorry, "a reached refusal is the sorry the reply did not name"),
        (S::RefusedForSorry, false, false, C::PolicySorry, "outside the predicate too"),
        (S::NoVerdict, true, false, C::Uncertified, "a cone refusal or an unfinished check certifies nothing"),
        (S::NoVerdict, true, true, C::PolicySorry, "a reported sorry"),
        (S::NoVerdict, false, false, C::Policy, "outside the predicate it is policy, not uncertified"),
    ];
    for (strict, certifiable, named, want, why) in classes {
        assert_eq!(
            shard_modulo_pass_class(*strict, *certifiable, *named),
            *want,
            "{why}: {strict:?} x certifiable={certifiable} x named={named}"
        );
    }
}

/// The file arm's audit route, the compiled-module audit that stands in when the modulo run
/// cannot import: which shards take its certifying pass, and where each verify is counted.
/// A strict refusal reached before the failed import stays sorry in the closure whatever
/// the audit reports (the reached-verdict rule the decl arm's table pins), so a refused
/// shard is never counted uncertified or clean.
#[test]
fn allow_sorry_file_arm_audit_route_keeps_a_reached_refusal() {
    use super::single_file::{shard_audit_certifies, shard_audit_class, ShardAuditClass as A, ShardStrict as S};
    use crate::zygote::AuditCertification as Cert;
    assert!(shard_audit_certifies(S::NoVerdict, true, false), "control: a clean file's shard with no verdict certifies");
    assert!(!shard_audit_certifies(S::NoVerdict, true, true), "a shard certifiable only on its cone never does");
    assert!(!shard_audit_certifies(S::NoVerdict, false, false), "outside the predicate it never does");
    assert!(!shard_audit_certifies(S::NotRun, true, false), "the shard's own sorry");
    assert!(!shard_audit_certifies(S::RefusedForSorry, true, false), "a reached refusal has its answer");
    // (strict, certifiable, certification, audit sorry, audit certifies) -> class
    let rows: &[(S, bool, Cert, bool, bool, A, &str)] = &[
        (S::NoVerdict, true, Cert::Certified, false, true, A::Clean, "control: a certifying pass is stored"),
        (S::NoVerdict, true, Cert::Unfinished, false, false, A::Uncertified, "no certifying verdict"),
        (S::NoVerdict, true, Cert::NotAttempted, false, false, A::Uncertified, "the cone shard's diagnostic audit"),
        (S::NoVerdict, false, Cert::NotAttempted, false, false, A::Policy, "outside the predicate"),
        (S::RefusedForSorry, true, Cert::Unfinished, false, false, A::PolicySorry, "a strict refusal survives an unfinished audit"),
        (S::RefusedForSorry, true, Cert::NotAttempted, false, false, A::PolicySorry, "and a diagnostic-only audit"),
        (S::NotRun, false, Cert::NotAttempted, false, false, A::PolicySorry, "the shard's own sorry"),
        (S::NoVerdict, true, Cert::Refused, false, false, A::PolicySorry, "a certifying refusal is sorry"),
        (S::NoVerdict, true, Cert::Certified, true, false, A::PolicySorry, "a reported sorry"),
    ];
    for (strict, certifiable, cert, sorry, certifies, want, why) in rows {
        assert_eq!(shard_audit_class(*strict, *certifiable, *cert, *sorry, *certifies), *want, "{why}");
    }
}

/// The file arm certifies only the text its strict check ran on. A shard of a file that is
/// not clean for certification is certifiable on its cone; the shard's own text stubs every
/// earlier theorem as `:= sorry`, and the worker exempts those stubs, so a strict pass there
/// proves nothing about an in-file `:= sorry` lemma the cone builder missed. The override
/// stands for such a miss: `gap_user`'s cone without the `gap_bad` it uses. Nothing may be
/// stored or served for `gap_user`. The green sibling, `gap_ok`, whose real cone is
/// complete, still verifies, is stored, and is served on the next run at both entrances.
#[test]
fn allow_sorry_file_arm_certifies_only_the_text_it_checked() -> Result<()> {
    use super::single_decl::{build_cone_scoped_decl_audit_source, decl_certifiable};
    use super::single_file::{CONE_OVERRIDE_FOR_TESTS, CONE_OVERRIDE_READS};
    let fixture_root = session_fixture_root();
    let _guard = crate::pack::tests::env_test_lock()
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let toolchain = include_str!("../../../../lean/lean-toolchain").trim();
    let tmp_dir = fixture_root.join(format!(
        "turbo_check_cone_gap_{}_{}",
        std::process::id(),
        pack::next_tmp_id()
    ));
    let _ = fs::remove_dir_all(&tmp_dir);
    let proj = tmp_dir.join("proj");
    fs::create_dir_all(proj.join("Mod"))?;
    fs::write(proj.join("lean-toolchain"), format!("{toolchain}\n"))?;
    fs::write(
        proj.join("lakefile.toml"),
        "name = \"cone_gap_pkg\"\ndefaultTargets = [\"Mod\"]\n\n[[lean_lib]]\nname = \"Mod\"\nglobs = [\"Mod.+\"]\n",
    )?;
    let gap_src = "theorem gap_bad : 1 = 1 := sorry\ntheorem gap_user : 1 = 1 := gap_bad\ntheorem gap_ok : 2 + 2 = 4 := rfl\n";
    let missed_cone = "theorem gap_user : 1 = 1 := gap_bad\n";
    let gap_file = proj.join("Mod/ConeGap.lean");
    fs::write(&gap_file, gap_src)?;

    // Controls, with no Lean: the real cone holds the lemma `gap_user` uses, so it is not
    // certifiable; the missed cone reads certifiable, so the override is a real miss; and
    // the sibling's real cone is complete and certifiable.
    let split = crate::splitter::split_lean_source(gap_src, &[]);
    let shard_of = |decl: &str| -> Result<&crate::splitter::TheoremShard> {
        let idx = crate::splitter::find_decl_shard_index(&split.shards, decl)?.context("decl shard")?;
        Ok(&split.shards[idx])
    };
    let real_user_cone = build_cone_scoped_decl_audit_source(gap_src, shard_of("gap_user")?);
    assert!(real_user_cone.contains("gap_bad : 1 = 1 := sorry"), "control: {real_user_cone}");
    assert!(!decl_certifiable(&split.hygiene, &real_user_cone), "control: the real cone is not certifiable");
    assert!(decl_certifiable(&split.hygiene, missed_cone), "control: the missed cone reads certifiable");
    let ok_cone = build_cone_scoped_decl_audit_source(gap_src, shard_of("gap_ok")?);
    assert!(decl_certifiable(&split.hygiene, &ok_cone), "control: the sibling is certifiable: {ok_cone}");

    let mut store = TurboStore::open(Some(&tmp_dir.join("cache")))?;
    let Ok((_ev, lean_bin)) = crate::pack::resolve_server_lean_env_and_bin(&store, toolchain, "")
    else {
        eprintln!("skipping the toolchain cell at {}:{}: no Lean toolchain", file!(), line!());
        let _ = fs::remove_dir_all(&tmp_dir);
        return Ok(());
    };
    if !lean_bin.exists() && Command::new(&lean_bin).arg("--version").output().is_err() {
        eprintln!("skipping the toolchain cell at {}:{}: no working Lean binary", file!(), line!());
        let _ = fs::remove_dir_all(&tmp_dir);
        return Ok(());
    }
    let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| -> Result<()> {
        CONE_OVERRIDE_FOR_TESTS.with(|o| {
            *o.borrow_mut() = Some(("gap_user".to_string(), missed_cone.to_string()));
        });
        CONE_OVERRIDE_READS.with(|n| n.set(0));
        let mut check_file = |file: &Path| {
            run_check_command_inner(
                &mut store,
                true,
                true,
                false,
                false,
                file.to_path_buf(),
                None,
                proj.clone(),
                None,
                false,
                None,
                true,
            )
        };
        let first = check_file(&gap_file)?;
        // The override is what the cell tests: without it gap_user is judged on its real cone,
        // which is not certifiable, and every count below reads the same. So the cell first
        // proves the arm read it, on this thread.
        assert!(
            CONE_OVERRIDE_READS.with(|n| n.get()) >= 1,
            "the file arm judged gap_user on the override's cone: {first}"
        );
        assert_eq!(first["status"], "verified_modulo_sorry", "{first}");
        assert_eq!(
            first["clean_shards_cached"], 1,
            "only the sibling whose cone is complete is stored: {first}"
        );
        let unstored = first["uncertified_verified"].as_u64().unwrap_or(0)
            + first["policy_verified"].as_u64().unwrap_or(0);
        assert_eq!(
            unstored, 2,
            "gap_bad and gap_user verify, unstored (uncertified {}, policy {}): {first}",
            first["uncertified_verified"], first["policy_verified"]
        );
        let second = check_file(&gap_file)?;
        assert_eq!(second["shard_hits"], 1, "only the sibling's receipt serves: {second}");
        drop(check_file);
        CONE_OVERRIDE_FOR_TESTS.with(|o| *o.borrow_mut() = None);

        let mut check = |file: &Path, decl: &str| {
            run_check_command_inner(
                &mut store,
                true,
                true,
                false,
                false,
                file.to_path_buf(),
                Some(decl.to_string()),
                proj.clone(),
                None,
                false,
                None,
                true,
            )
        };
        let ok_hit = check(&gap_file, "gap_ok")?;
        assert_eq!(
            ok_hit["status"], "theorem_cache_hit",
            "the decl entrance serves the sibling's stored receipt: {ok_hit}"
        );
        let user = check(&gap_file, "gap_user")?;
        assert_ne!(user["status"], "theorem_cache_hit", "no receipt serves gap_user: {user}");
        assert_eq!(user["receipts_persisted"], false, "{user}");
        let user_key = user["shard_key"].as_str().context("gap_user shard_key")?.to_string();
        drop(check);
        assert!(
            store.get_cached_action_no_hit_bump(&user_key, "trusted")?.is_none(),
            "no trusted row for the shard whose cone missed its sorry lemma"
        );
        Ok(())
    }));
    CONE_OVERRIDE_FOR_TESTS.with(|o| *o.borrow_mut() = None);
    let _ = fs::remove_dir_all(&tmp_dir);
    match res {
        Ok(r) => r,
        Err(p) => std::panic::resume_unwind(p),
    }
}

/// A decl whose own text is clean but that uses an in-file sorry the worker does not exempt
/// (`:= by sorry`, `admit`, a `decreasing_by sorry` termination proof) takes the
/// sorry-caused route under `--allow-sorry`: the strict check refuses with the pinned sorry
/// lines only, so the modulo run gives `verified_modulo_sorry` with the sorry found and
/// nothing is stored. Reading that refusal as any other strict failure would fail a file
/// that passed before strict-first; the file entrance reads the same files the same way.
#[test]
fn allow_sorry_decl_arm_routes_an_in_file_non_exempt_sorry_as_sorry_caused() -> Result<()> {
    let fixture_root = session_fixture_root();
    let _guard = crate::pack::tests::env_test_lock()
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let toolchain = include_str!("../../../../lean/lean-toolchain").trim();
    let tmp_dir = fixture_root.join(format!(
        "turbo_check_non_exempt_sorry_{}_{}",
        std::process::id(),
        pack::next_tmp_id()
    ));
    let _ = fs::remove_dir_all(&tmp_dir);
    let proj = tmp_dir.join("proj");
    fs::create_dir_all(proj.join("Mod"))?;
    fs::write(proj.join("lean-toolchain"), format!("{toolchain}\n"))?;
    fs::write(
        proj.join("lakefile.toml"),
        "name = \"non_exempt_pkg\"\ndefaultTargets = [\"Mod\"]\n\n[[lean_lib]]\nname = \"Mod\"\nglobs = [\"Mod.+\"]\n",
    )?;
    // The fourth field is the theorem whose own text holds the sorry, which the file entrance
    // attributes by name; for the termination proof, whether the def is a shard of its own is
    // the splitter's call, so the file entrance is held only to attributing some decl.
    let cases: [(&str, &str, &str, Option<&str>); 3] = [
        (
            "Mod/BySorry.lean",
            "theorem dep_bs : 1 = 1 := by sorry\ntheorem uses_bs : 1 = 1 := dep_bs\n",
            "uses_bs",
            Some("dep_bs"),
        ),
        (
            "Mod/Admit.lean",
            "theorem dep_ad : 1 = 1 := by admit\ntheorem uses_ad : 1 = 1 := dep_ad\n",
            "uses_ad",
            Some("dep_ad"),
        ),
        (
            "Mod/WfSorry.lean",
            "def wfF : Nat → Nat\n  | 0 => 0\n  | n + 1 => wfF n\ntermination_by n => n\ndecreasing_by sorry\ntheorem uses_wf : wfF 0 = wfF 0 := rfl\n",
            "uses_wf",
            None,
        ),
    ];
    for (rel, src, _, _) in &cases {
        fs::write(proj.join(rel), src)?;
    }
    let mut store = TurboStore::open(Some(&tmp_dir.join("cache")))?;
    let Ok((_ev, lean_bin)) = crate::pack::resolve_server_lean_env_and_bin(&store, toolchain, "")
    else {
        eprintln!("skipping the toolchain cell at {}:{}: no Lean toolchain", file!(), line!());
        let _ = fs::remove_dir_all(&tmp_dir);
        return Ok(());
    };
    if !lean_bin.exists() && Command::new(&lean_bin).arg("--version").output().is_err() {
        eprintln!("skipping the toolchain cell at {}:{}: no working Lean binary", file!(), line!());
        let _ = fs::remove_dir_all(&tmp_dir);
        return Ok(());
    }
    let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| -> Result<()> {
        for (rel, _, decl, holder) in &cases {
            let file = proj.join(rel);
            let out = run_check_command_inner(
                &mut store,
                true,
                true,
                false,
                false,
                file.clone(),
                Some(decl.to_string()),
                proj.clone(),
                None,
                false,
                None,
                true,
            )?;
            assert_eq!(out["status"], "verified_modulo_sorry", "{decl}: {out}");
            assert_eq!(out["used_sorry"], true, "{decl}: the strict refusal is the sorry found: {out}");
            assert_eq!(out["sorry_unaudited"], false, "{decl}: {out}");
            assert_eq!(out["receipts_persisted"], false, "{decl}: nothing is stored: {out}");
            let whole = run_check_command_inner(
                &mut store,
                true,
                true,
                false,
                false,
                file,
                None,
                proj.clone(),
                None,
                false,
                None,
                true,
            )?;
            assert_eq!(whole["status"], "verified_modulo_sorry", "{decl}, file entrance: {whole}");
            // `used_sorry` starts from the file's own hygiene here, so it reads true whatever
            // the arm decided; the sorry's attribution is what the arm decided.
            let named: Vec<&str> = whole["sorry_decls"]
                .as_array()
                .map(|a| a.iter().filter_map(|v| v.as_str()).collect())
                .unwrap_or_default();
            assert!(!named.is_empty(), "{decl}, file entrance: a decl holds the sorry: {whole}");
            assert_eq!(whole["sorry_count"], named.len(), "{decl}, file entrance: {whole}");
            if let Some(holder) = holder {
                assert!(
                    named.iter().any(|d| d == holder || d.ends_with(&format!(".{holder}"))),
                    "{decl}, file entrance: the sorry is attributed to `{holder}`: {whole}"
                );
            }
            // Entrance parity: every holder the decl entrance names, the file entrance names,
            // whichever entrance spells the name qualified. Held only where the holder is a
            // theorem of its own; the termination proof's shard is the splitter's call.
            let same = |a: &str, b: &str| a == b || a.ends_with(&format!(".{b}")) || b.ends_with(&format!(".{a}"));
            let decl_named = if holder.is_some() { out["sorry_decls"].as_array() } else { None };
            for held in decl_named.into_iter().flatten().filter_map(|v| v.as_str()) {
                assert!(
                    named.iter().any(|d| same(d, held)),
                    "{decl}: `{held}` is named under --decl but not under the file: {out} / {whole}"
                );
            }
        }
        Ok(())
    }));
    let _ = fs::remove_dir_all(&tmp_dir);
    match res {
        Ok(r) => r,
        Err(p) => std::panic::resume_unwind(p),
    }
}

/// The `--allow-sorry` decl arm's decision table, end to end: what runs after the strict
/// check, and the answer every combination of outcomes gives. The integration cell below
/// exercises the wiring only where Lean is installed; this pins the table itself.
/// Columns: the strict outcome (the sorry-caused gate is its `RefusedForSorry` row), the
/// modulo route's outcome, and the one certifiability predicate. A strict pass is the
/// answer only for a certifiable decl; every modulo run after a strict run gets a budget
/// of its own; a strict refusal, once reached, is sorry in the closure whatever a later run
/// does; a strict failure that is not sorry-caused, or a strict timeout, fails the check in
/// one run.
#[test]
fn allow_sorry_decl_decision_table() {
    use super::single_decl::{
        allow_sorry_decl_answer, allow_sorry_modulo_run, DeclAnswer, ModuloOutcome, ModuloRun,
        StrictOutcome,
    };
    use crate::zygote::AuditCertification as Cert;
    use ModuloOutcome as M;
    use StrictOutcome as S;

    let answer = |status, used_sorry, sorry_unaudited, stored, uncertified| DeclAnswer {
        status,
        used_sorry,
        sorry_unaudited,
        stored,
        uncertified,
    };
    let verified = answer("theorem_verified", false, false, true, false);
    let found = answer("verified_modulo_sorry", true, false, false, false);
    let unaudited = answer("verified_modulo_sorry", false, true, false, false);
    let uncertified = answer("verified_modulo_sorry", false, true, false, true);

    assert_eq!(allow_sorry_modulo_run(S::Passed), ModuloRun::None);
    assert_eq!(allow_sorry_modulo_run(S::NotRunOwnSorry), ModuloRun::OnRunBudget);
    for strict in [S::RefusedForSorry, S::Unfinished] {
        assert_eq!(allow_sorry_modulo_run(strict), ModuloRun::OnOwnBudget, "{strict:?}: a post-strict run has its own budget");
    }
    for strict in [S::RefusedOther, S::TimedOut] {
        assert_eq!(allow_sorry_modulo_run(strict), ModuloRun::FailWithStrictReply, "{strict:?}: one run");
    }

    let audited = |certification| M::Audited { certification, sorry: false };
    let rows: &[(StrictOutcome, ModuloOutcome, bool, DeclAnswer, &str)] = &[
        (S::Passed, M::NotRun, true, verified, "a certifiable strict pass verifies and is stored, one run"),
        (S::Passed, M::NotRun, false, unaudited, "a strict pass outside the predicate certifies nothing"),
        (S::RefusedForSorry, M::Passed { sorry: true }, true, found, "the closure's sorry, two runs"),
        (S::RefusedForSorry, M::Passed { sorry: false }, true, found, "the refusal is the sorry the modulo reply did not name"),
        (S::RefusedForSorry, audited(Cert::NotAttempted), true, found, "a reached refusal survives the modulo route's import failure"),
        (S::Unfinished, M::Passed { sorry: false }, true, uncertified, "an unfinished strict check certifies nothing"),
        (S::Unfinished, M::Passed { sorry: false }, false, unaudited, "outside the predicate it is policy, not uncertified"),
        (S::Unfinished, M::Passed { sorry: true }, true, found, "a reported sorry"),
        (S::Unfinished, audited(Cert::Certified), true, verified, "a certifying audit stands in"),
        (S::Unfinished, audited(Cert::Certified), false, unaudited, "only for a certifiable decl"),
        (S::Unfinished, audited(Cert::Refused), true, found, "a certifying refusal is sorry"),
        (S::Unfinished, audited(Cert::Unfinished), true, uncertified, "no verdict anywhere"),
        (S::NotRunOwnSorry, M::Passed { sorry: true }, false, found, "the decl's own sorry"),
        (S::NotRunOwnSorry, M::Passed { sorry: false }, false, found, "the decl's own sorry, unnamed by the reply"),
        (S::NotRunOwnSorry, audited(Cert::NotAttempted), false, found, "the decl's own sorry through the audit"),
    ];
    for (strict, modulo, certifiable, want, why) in rows {
        assert_eq!(
            allow_sorry_decl_answer(*strict, *modulo, *certifiable),
            *want,
            "{why}: {strict:?} x {modulo:?} x certifiable={certifiable}"
        );
    }
}

/// An unaudited `--allow-sorry` decl answer states its true cause, never a sorry that does
/// not exist: a file that is not certifiable for a reason other than sorry (the
/// `implemented_by` shape) names that; a decl whose cone holds a sorry names the cone; a
/// certifiable decl with no verdict says no check reached one. Answers that are not
/// unaudited carry no cause.
#[test]
fn allow_sorry_unaudited_reason_names_the_true_cause() {
    use super::single_decl::{
        allow_sorry_decl_answer, allow_sorry_unaudited_reason, ModuloOutcome as M, StrictOutcome as S,
        UnauditedReason as R,
    };
    // (strict, modulo, certifiable, file clean modulo sorry, cone text holds a sorry) -> cause
    let rows: &[(S, M, bool, bool, bool, Option<R>, &str)] = &[
        (S::Passed, M::NotRun, false, false, false, Some(R::FileNotCertifiable), "a strict pass in a file blocked by a non-sorry item"),
        (S::Passed, M::NotRun, false, true, true, Some(R::ConeHoldsSorry), "a strict pass whose cone holds a sorry"),
        (S::Passed, M::NotRun, false, false, true, Some(R::ConeHoldsSorry), "a cone sorry beside a non-sorry blocker is named first"),
        (S::Unfinished, M::Passed { sorry: false }, true, true, false, Some(R::NoVerdict), "a certifiable decl with no verdict"),
        (S::Unfinished, M::Passed { sorry: false }, false, false, false, Some(R::FileNotCertifiable), "no verdict, in a blocked file"),
        (S::Unfinished, M::Passed { sorry: false }, false, false, true, Some(R::ConeHoldsSorry), "no verdict, with a cone sorry in a blocked file"),
        (S::Passed, M::NotRun, true, true, false, None, "a stored verify is audited"),
        (S::RefusedForSorry, M::Passed { sorry: true }, true, true, false, None, "a found sorry is not unaudited"),
    ];
    for (strict, modulo, certifiable, clean_modulo_sorry, cone_has_sorry, want, why) in rows {
        let answer = allow_sorry_decl_answer(*strict, *modulo, *certifiable);
        assert_eq!(
            allow_sorry_unaudited_reason(&answer, *certifiable, *clean_modulo_sorry, *cone_has_sorry),
            *want,
            "{why}"
        );
    }
    assert_eq!(R::FileNotCertifiable.as_str(), "file_not_certifiable");
    assert_eq!(R::ConeHoldsSorry.as_str(), "cone_holds_sorry");
    assert_eq!(R::NoVerdict.as_str(), "no_verdict");
}

/// A non-sorry blocker is named whatever cause an `--allow-sorry` answer states: a cone sorry
/// named first beside an `implemented_by` does not hide the item. The certifiability
/// predicate and the cone-sorry cause read one cone text, the cone without its comments, so
/// a sorry in a comment counts for neither and a cone that reads certifiable never holds a
/// sorry.
#[test]
fn allow_sorry_names_a_non_sorry_blocker_whatever_the_cause() {
    use super::single_decl::{
        allow_sorry_unaudited_reason, allow_sorry_decl_answer, cone_hygiene, decl_certifiable,
        file_not_certifiable_items, not_certifiable_items_text, ModuloOutcome as M, StrictOutcome as S,
        UnauditedReason as R,
    };
    let blocked_src = concat!(
        "def implG (n : Nat) : Nat := n\n",
        "@[implemented_by implG] def g (n : Nat) : Nat := n\n",
        "theorem lemS : 1 = 1 := sorry\n",
        "theorem usesLemS : 1 = 1 := lemS\n",
    );
    let blocked = crate::splitter::split_lean_source(blocked_src, &[]).hygiene;
    let cone = "theorem lemS : 1 = 1 := sorry\ntheorem usesLemS : 1 = 1 := lemS\n";
    let cone_has_sorry = cone_hygiene(cone).has_sorry;
    assert!(cone_has_sorry, "control: the cone holds the lemma's sorry");
    let answer = allow_sorry_decl_answer(S::Passed, M::NotRun, false);
    assert_eq!(
        allow_sorry_unaudited_reason(&answer, false, blocked.is_clean_modulo_sorry(), cone_has_sorry),
        Some(R::ConeHoldsSorry),
        "control: the cone's sorry is the cause named"
    );
    let items = file_not_certifiable_items(&blocked).expect("the blocked file names its items");
    assert!(
        items.iter().any(|i| i.contains("implemented_by")),
        "the blocker is named beside the cone's sorry: {items:?}"
    );
    let sorry_only = crate::splitter::split_lean_source("theorem lemS : 1 = 1 := sorry\n", &[]).hygiene;
    assert!(sorry_only.is_clean_modulo_sorry(), "control: a sorry alone blocks nothing else");
    assert_eq!(file_not_certifiable_items(&sorry_only), None, "a file clean modulo sorry names no items");
    // The text both arms print: the items, or the hygiene gate's own words for an empty list,
    // never an empty field.
    assert_eq!(not_certifiable_items_text(&items), items.join(", "));
    assert_eq!(
        not_certifiable_items_text(&[]),
        "file contains forbidden axioms or checking-weakening options"
    );

    // One reading of the cone for both sites.
    let commented = "-- a sorry in a comment\ntheorem t : True := trivial\n";
    for cone in [cone, commented, "theorem t : True := trivial\n"] {
        let rep = cone_hygiene(cone);
        let certifiable = decl_certifiable(&sorry_only, cone);
        assert_eq!(certifiable, rep.is_clean_for_certification(), "{cone:?}");
        assert!(!(certifiable && rep.has_sorry), "a certifiable cone holds no sorry: {cone:?}");
    }
    assert!(!cone_hygiene(commented).has_sorry, "a comment's sorry is no sorry of the cone");
    assert!(decl_certifiable(&sorry_only, commented), "nor does it block the cone");
}

/// A sorry-free decl in a file that is not certifiable for a reason other than sorry (an
/// `implemented_by`) is answered unaudited under `--allow-sorry` with that reason: no sorry
/// is attributed, the summary is not labelled modulo sorry, and the items are named. A decl
/// whose cone holds an in-file sorry lemma beside the same blocker names the cone's sorry as
/// the cause and still names the blocking items.
///
/// Where the design reaches that answer: only where the blocker is outside the text the decl's
/// runs elaborate. That text is the decl's cone (`build_cone_scoped_decl_audit_source`), which
/// keeps every implicit dependency at or before the decl, an `implemented_by` or `csimp` decl
/// among them (`has_synthesis_attribute`), and after the decl keeps only an attachment that
/// names a decl the cone needs (`test_cone_post_target_runtime_attachments`). The worker's
/// kernel gate audits every declaration a run adds (`auditNewKernelDecls`, which
/// `--allow-sorry` relaxes for `sorryAx` alone), so a blocker before the decl refuses the
/// strict run itself, and the check fails loud through the gate; the decl arm screens only
/// the decl's own lines before running (`target_hygiene_violations`). So the naming cases
/// put an unrelated blocker after the decl, and a third case keeps it before the decl and
/// asserts the gate's refusal, which is load-bearing: a run never verifies a text that adds
/// an `implemented_by`.
#[test]
fn allow_sorry_decl_arm_names_a_non_sorry_blocker_as_the_cause() -> Result<()> {
    let fixture_root = session_fixture_root();
    let _guard = crate::pack::tests::env_test_lock()
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let toolchain = include_str!("../../../../lean/lean-toolchain").trim();
    let tmp_dir = fixture_root.join(format!(
        "turbo_check_non_sorry_blocker_{}_{}",
        std::process::id(),
        pack::next_tmp_id()
    ));
    let _ = fs::remove_dir_all(&tmp_dir);
    let proj = tmp_dir.join("proj");
    fs::create_dir_all(proj.join("Mod"))?;
    fs::write(proj.join("lean-toolchain"), format!("{toolchain}\n"))?;
    fs::write(
        proj.join("lakefile.toml"),
        "name = \"non_sorry_blocker_pkg\"\ndefaultTargets = [\"Mod\"]\n\n[[lean_lib]]\nname = \"Mod\"\nglobs = [\"Mod.+\"]\n",
    )?;
    // The same blocker, after the decl, beside an in-file sorry lemma the decl uses: the worker
    // exempts the lemma as a host stub, so the strict check passes, and only the cone text
    // knows the decl's proof goes through a sorry. The cause named is the cone's sorry.
    let sorry_file = proj.join("Mod/ImplBySorry.lean");
    fs::write(
        &sorry_file,
        concat!(
            "theorem lemS : 1 = 1 := sorry\n",
            "theorem usesLemS : 1 = 1 := lemS\n",
            "def implG (n : Nat) : Nat := n\n",
            "@[implemented_by implG] def g (n : Nat) : Nat := n\n",
        ),
    )?;
    // An unrelated blocker after the decl: outside its cone, so the strict run passes and only
    // the file's hygiene names the blocker.
    let file = proj.join("Mod/ImplBy.lean");
    fs::write(
        &file,
        "theorem two : 2 + 2 = 4 := rfl\ndef implF (n : Nat) : Nat := n\n@[implemented_by implF] def f (n : Nat) : Nat := n\n",
    )?;
    // The blocker before the decl: kept in its cone as an implicit dependency, so the kernel
    // gate refuses the run.
    let gated_file = proj.join("Mod/ImplByFirst.lean");
    fs::write(
        &gated_file,
        "def implH (n : Nat) : Nat := n\n@[implemented_by implH] def h (n : Nat) : Nat := n\ntheorem three : 3 = 3 := rfl\n",
    )?;
    let mut store = TurboStore::open(Some(&tmp_dir.join("cache")))?;
    let Ok((_ev, lean_bin)) = crate::pack::resolve_server_lean_env_and_bin(&store, toolchain, "")
    else {
        eprintln!("skipping the toolchain cell at {}:{}: no Lean toolchain", file!(), line!());
        let _ = fs::remove_dir_all(&tmp_dir);
        return Ok(());
    };
    if !lean_bin.exists() && Command::new(&lean_bin).arg("--version").output().is_err() {
        eprintln!("skipping the toolchain cell at {}:{}: no working Lean binary", file!(), line!());
        let _ = fs::remove_dir_all(&tmp_dir);
        return Ok(());
    }
    let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| -> Result<()> {
        let gated = run_check_command_inner(
            &mut store,
            true,
            true,
            false,
            false,
            gated_file.clone(),
            Some("three".to_string()),
            proj.clone(),
            None,
            false,
            None,
            true,
        )
        .expect_err("a shard that adds an implemented_by never verifies");
        let gated = format!("{gated:#}");
        assert!(
            gated.contains("[TurboLean.KernelGate] extern/implemented_by bypass on `h`"),
            "the kernel gate refuses the run and names the blocker: {gated}"
        );

        let out = run_check_command_inner(
            &mut store,
            true,
            true,
            false,
            false,
            file.clone(),
            Some("two".to_string()),
            proj.clone(),
            None,
            false,
            None,
            true,
        )?;
        assert_eq!(out["used_sorry"], false, "no sorry is attributed: {out}");
        assert_eq!(out["sorry_count"], 0, "{out}");
        assert_eq!(out["sorry_unaudited"], true, "{out}");
        assert_eq!(out["unaudited_reason"], "file_not_certifiable", "the true cause: {out}");
        assert!(
            out["not_certifiable_items"]
                .as_array()
                .is_some_and(|items| items.iter().any(|i| i.as_str().is_some_and(|s| s.contains("implemented_by")))),
            "the blocking item is named: {out}"
        );
        let summary = out["compact_summary"].as_str().context("compact_summary")?;
        assert!(summary.starts_with("UNAUDITED "), "the label names no sorry: {summary}");
        assert!(!summary.contains("SORRY"), "{summary}");
        assert_eq!(out["receipts_persisted"], false, "{out}");

        let uses = run_check_command_inner(
            &mut store,
            true,
            true,
            false,
            false,
            sorry_file.clone(),
            Some("usesLemS".to_string()),
            proj.clone(),
            None,
            false,
            None,
            true,
        )?;
        assert_eq!(uses["sorry_unaudited"], true, "control: the answer is unaudited: {uses}");
        assert_eq!(
            uses["unaudited_reason"], "cone_holds_sorry",
            "a cone sorry beside a non-sorry blocker is the cause named: {uses}"
        );
        assert!(
            uses["not_certifiable_items"]
                .as_array()
                .is_some_and(|items| items.iter().any(|i| i.as_str().is_some_and(|s| s.contains("implemented_by")))),
            "the cone's sorry named first does not hide the blocking item: {uses}"
        );
        assert_eq!(uses["receipts_persisted"], false, "{uses}");
        Ok(())
    }));
    let _ = fs::remove_dir_all(&tmp_dir);
    match res {
        Ok(r) => r,
        Err(p) => std::panic::resume_unwind(p),
    }
}

/// The certifiability predicate is computed by the host from the source text of the file
/// and of the decl's cone, never from a zygote reply: the worker exempts an in-file
/// `:= sorry` lemma as a host stub in both the strict and the modulo run, so no reply names
/// that lemma's sorry, and only the cone text can. A decl that uses such a lemma is
/// therefore not certifiable; a clean decl beside a sorry sibling it does not use is; a
/// decl beside a non-sorry blocking item is not (the plain path decides that file in the
/// compiled-module audit). A clean file is the control.
#[test]
fn allow_sorry_decl_certifiability_reads_the_cone_source() -> Result<()> {
    use super::single_decl::{build_cone_scoped_decl_audit_source, decl_certifiable};
    let cell = |src: &str, decl: &str| -> Result<(bool, String)> {
        let split = crate::splitter::split_lean_source(src, &[]);
        let idx = crate::splitter::find_decl_shard_index(&split.shards, decl)?.context("decl shard")?;
        let cone = build_cone_scoped_decl_audit_source(src, &split.shards[idx]);
        Ok((decl_certifiable(&split.hygiene, &cone), cone))
    };
    let (clean, _) = cell("theorem clean_thm : 2 + 2 = 4 := rfl\n", "clean_thm")?;
    assert!(clean, "control: a clean file is certifiable");
    let (uses, cone) = cell("theorem sib_bad : 1 = 1 := sorry\ntheorem uses_sib : 1 = 1 := sib_bad\n", "uses_sib")?;
    assert!(cone.contains("sib_bad : 1 = 1 := sorry"), "control: the used lemma is in the cone: {cone}");
    assert!(!uses, "a decl whose cone holds an in-file `:= sorry` lemma is not certifiable");
    let (beside, cone) = cell("theorem sibling_bad : 1 = 2 := sorry\ntheorem sibling_ok : 2 + 2 = 4 := rfl\n", "sibling_ok")?;
    assert!(!cone.contains("sorry"), "control: an unused sorry sibling is outside the cone: {cone}");
    assert!(beside, "a clean decl beside a sorry sibling it does not use is certifiable");
    let (impl_by, _) = cell(
        "def implF (n : Nat) : Nat := n\n@[implemented_by implF] def f (n : Nat) : Nat := n\ntheorem two : 2 + 2 = 4 := rfl\n",
        "two",
    )?;
    assert!(!impl_by, "a file that is not clean modulo sorry certifies no decl here");
    Ok(())
}

/// `check --decl --allow-sorry` stores a receipt only on a STRICT verdict, and reports the
/// sorry a strict refusal proves. The divergence case: a `partial def` in the target's prefix
/// whose body reaches an imported sorry. The modulo-sorry check passes it with no sorry
/// reported (the prefix run's own sorry list is dropped, and the final run's prefix scan
/// skips the auxiliary `loopF._unsafe_rec`, while the opaque `loopF` is clean), but the
/// strict check refuses it. Nothing may be stored, and the status may not read
/// `theorem_verified`: the two checks differ only in `--allow-sorry`, so the refusal is sorry
/// in the closure, attributed to the target because no reply names it. Only the strict check
/// can see that hidden sorry. Every decl with no sorry in its own text runs the strict check
/// first; a sorry-caused refusal is followed by the modulo run, which gives the status, so a
/// decl that reaches the imported sorry'd lemma directly reads `verified_modulo_sorry` with
/// the sorry found. A clean decl beside a sorry sibling it does not use is certifiable: one
/// strict run verifies and stores it, and the next check serves the receipt. A clean decl
/// that USES an in-file `:= sorry` lemma passes the strict check (the worker exempts that
/// lemma as a host stub) but is not certifiable: it reads `verified_modulo_sorry` with its
/// sorry unaudited, nothing is stored, and the file entrance stores and serves nothing for
/// it either. A clean decl in another file is the control that this test can see a store
/// and a clean status at all.
#[test]
fn allow_sorry_decl_arm_stores_only_on_a_strict_verdict() -> Result<()> {
    let fixture_root = session_fixture_root();
    let _guard = crate::pack::tests::env_test_lock()
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let toolchain = include_str!("../../../../lean/lean-toolchain").trim();
    let tmp_dir = fixture_root.join(format!(
        "turbo_check_strict_first_{}_{}",
        std::process::id(),
        pack::next_tmp_id()
    ));
    let _ = fs::remove_dir_all(&tmp_dir);
    let proj = tmp_dir.join("proj");
    fs::create_dir_all(proj.join("Dep"))?;
    fs::create_dir_all(proj.join("Mod"))?;
    fs::write(proj.join("lean-toolchain"), format!("{toolchain}\n"))?;
    fs::write(
        proj.join("lakefile.toml"),
        "name = \"strict_first_pkg\"\ndefaultTargets = [\"Dep\"]\n\n[[lean_lib]]\nname = \"Dep\"\nglobs = [\"Dep.+\"]\n\n[[lean_lib]]\nname = \"Mod\"\nglobs = [\"Mod.+\"]\n",
    )?;
    fs::write(
        proj.join("Dep/Helper.lean"),
        "def helperBad (n : Nat) : Bool := sorry\n",
    )?;
    let loop_file = proj.join("Mod/Loop.lean");
    fs::write(
        &loop_file,
        "import Dep.Helper\npartial def loopF (n : Nat) : Nat := if helperBad n then loopF (n + 1) else n\ntheorem loopF_refl : loopF 0 = loopF 0 := rfl\n",
    )?;
    let clean_file = proj.join("Mod/Clean.lean");
    fs::write(&clean_file, "theorem clean_thm : 2 + 2 = 4 := rfl\n")?;
    // A decl whose own text is clean but whose closure reaches the imported sorry'd lemma.
    let uses_bad_file = proj.join("Mod/UsesBad.lean");
    fs::write(
        &uses_bad_file,
        "import Dep.Helper\ntheorem uses_bad : helperBad 0 = helperBad 0 := rfl\n",
    )?;
    // A clean decl beside a sorry sibling it does not use: certifiable, so stored.
    let sibling_file = proj.join("Mod/Sibling.lean");
    fs::write(
        &sibling_file,
        "theorem sibling_bad : 1 = 2 := sorry\ntheorem sibling_ok : 2 + 2 = 4 := rfl\n",
    )?;
    // A clean decl that uses an in-file `:= sorry` lemma: its strict pass certifies nothing.
    let uses_sib_file = proj.join("Mod/UsesSib.lean");
    fs::write(
        &uses_sib_file,
        "theorem sib_bad : 1 = 1 := sorry\ntheorem uses_sib : 1 = 1 := sib_bad\n",
    )?;

    let mut store = TurboStore::open(Some(&tmp_dir.join("cache")))?;
    let Ok((_ev, lean_bin)) = crate::pack::resolve_server_lean_env_and_bin(&store, toolchain, "")
    else {
        eprintln!("skipping the toolchain cell at {}:{}: no Lean toolchain", file!(), line!());
        let _ = fs::remove_dir_all(&tmp_dir);
        return Ok(());
    };
    if !lean_bin.exists() && Command::new(&lean_bin).arg("--version").output().is_err() {
        eprintln!("skipping the toolchain cell at {}:{}: no working Lean binary", file!(), line!());
        let _ = fs::remove_dir_all(&tmp_dir);
        return Ok(());
    }
    let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| -> Result<()> {
        // `Dep` holds a sorry, which a trusted build refuses by design, so stock Lake builds
        // it; the check only imports its `.olean`.
        let cfg = crate::module_builder::resolve_project_config(&proj)?;
        let lake_bin = cfg.lean_bin.parent().context("lean bin parent")?.join("lake");
        let built = Command::new(&lake_bin)
            .args(["build", "Dep.Helper"])
            .env("SANDBOXED_ALLOW_RAW_LAKE", "1")
            .current_dir(&proj)
            .output()?;
        anyhow::ensure!(
            built.status.success(),
            "stock lake build of Dep.Helper failed: {}",
            String::from_utf8_lossy(&built.stderr)
        );
        crate::module_builder::reset_lake_inputs_tag_memo();
        let mut check = |file: &Path, decl: &str| {
            run_check_command_inner(
                &mut store,
                true,
                true,
                false,
                false,
                file.to_path_buf(),
                Some(decl.to_string()),
                proj.clone(),
                None,
                false,
                None,
                true,
            )
        };

        // Control: a clean decl passes the strict check and is stored, so the store is
        // observable here.
        let clean = check(&clean_file, "clean_thm")?;
        assert_eq!(clean["status"], "theorem_verified", "control: {clean}");
        assert_eq!(clean["receipts_persisted"], true, "control: a strict pass stores: {clean}");
        let clean_key = clean["shard_key"].as_str().context("control shard_key")?.to_string();
        // The stored receipt serves the next check, and the hit's JSON carries the
        // allow-sorry fields every other arm carries, `sorry_unaudited` included.
        let hit = check(&clean_file, "clean_thm")?;
        assert_eq!(hit["status"], "theorem_cache_hit", "control: the stored receipt serves: {hit}");
        assert_eq!(hit["sorry_unaudited"], false, "a hit serves a certified receipt: {hit}");

        assert_eq!(clean["used_sorry"], false, "control: {clean}");
        let looped = check(&loop_file, "loopF_refl")?;
        assert_eq!(
            looped["status"], "verified_modulo_sorry",
            "a strict refusal is sorry in the closure, whatever the modulo reply names: {looped}"
        );
        assert_eq!(looped["used_sorry"], true, "{looped}");
        assert!(
            looped["sorry_decls"]
                .as_array()
                .is_some_and(|d| d.iter().any(|n| n == "loopF_refl")),
            "the unnamed sorry is attributed to the target: {looped}"
        );
        assert_eq!(
            looped["receipts_persisted"], false,
            "a shard the strict check refuses is never stored: {looped}"
        );
        assert_eq!(
            looped["receipts_persistence"], "not_due",
            "the strict check reached its verdict, so the miss is policy, not uncertified: {looped}"
        );
        let looped_key = looped["shard_key"].as_str().context("shard_key")?.to_string();
        let uses_bad = check(&uses_bad_file, "uses_bad")?;
        assert_eq!(uses_bad["status"], "verified_modulo_sorry", "{uses_bad}");
        assert_eq!(uses_bad["used_sorry"], true, "the closure's sorry is reported: {uses_bad}");
        assert_eq!(uses_bad["sorry_unaudited"], false, "a found sorry is not unaudited: {uses_bad}");
        assert_eq!(uses_bad["receipts_persisted"], false, "a decl whose closure holds sorry is never stored: {uses_bad}");
        assert_eq!(uses_bad["receipts_persistence"], "not_due", "{uses_bad}");
        let sibling = check(&sibling_file, "sibling_ok")?;
        assert_eq!(
            sibling["status"], "theorem_verified",
            "a certifiable decl beside an unused sorry sibling verifies on its strict pass: {sibling}"
        );
        assert_eq!(sibling["sorry_unaudited"], false, "the strict pass audited its sorry: {sibling}");
        assert_eq!(clean["sorry_unaudited"], false, "control: a strict pass audited the sorry: {clean}");
        assert_eq!(sibling["used_sorry"], false, "no sorry is known, so none is claimed: {sibling}");
        assert_eq!(sibling["sorry_count"], 0, "and none is attributed: {sibling}");
        assert_eq!(sibling["receipts_persisted"], true, "a certifiable strict pass is stored: {sibling}");
        let sibling_hit = check(&sibling_file, "sibling_ok")?;
        assert_eq!(sibling_hit["status"], "theorem_cache_hit", "the stored receipt serves with no run: {sibling_hit}");
        let uses_sib = check(&uses_sib_file, "uses_sib")?;
        assert_eq!(
            uses_sib["status"], "verified_modulo_sorry",
            "a strict pass over an exempted `:= sorry` lemma is no certification: {uses_sib}"
        );
        assert_eq!(uses_sib["sorry_unaudited"], true, "no check audited its cone's sorry: {uses_sib}");
        assert_eq!(uses_sib["used_sorry"], false, "no reply names a sorry, so none is claimed: {uses_sib}");
        assert_eq!(uses_sib["receipts_persisted"], false, "nothing is stored for it: {uses_sib}");
        assert_eq!(uses_sib["receipts_persistence"], "not_due", "the miss is policy: {uses_sib}");
        let uses_sib_key = uses_sib["shard_key"].as_str().context("uses_sib shard_key")?.to_string();
        let uses_sib_again = check(&uses_sib_file, "uses_sib")?;
        assert_eq!(uses_sib_again["status"], "verified_modulo_sorry", "and no receipt serves it later: {uses_sib_again}");
        drop(check);
        assert!(
            store.get_cached_action_no_hit_bump(&uses_sib_key, "trusted")?.is_none(),
            "no trusted row for a decl whose cone holds a sorry"
        );
        assert!(
            store.get_cached_action_no_hit_bump(&clean_key, "trusted")?.is_some(),
            "control: the clean decl's trusted row exists"
        );
        assert!(
            store.get_cached_action_no_hit_bump(&looped_key, "trusted")?.is_none(),
            "no trusted row for the strict-refused decl"
        );

        // The file entrance reads the same refusal the same way.
        let mut check_file = |file: &Path| {
            run_check_command_inner(
                &mut store,
                true,
                true,
                false,
                false,
                file.to_path_buf(),
                None,
                proj.clone(),
                None,
                false,
                None,
                true,
            )
        };
        // Control: a clean file reads clean at this entrance (verified, or a hit on the receipt
        // the decl check stored).
        let clean_whole = check_file(&clean_file)?;
        assert!(
            clean_whole["status"] == "file_verified" || clean_whole["status"] == "all_shards_cached",
            "control: {clean_whole}"
        );
        let looped_whole = check_file(&loop_file)?;
        assert_eq!(
            looped_whole["status"], "verified_modulo_sorry",
            "the file entrance reports the sorry the strict refusal proves: {looped_whole}"
        );
        assert_eq!(looped_whole["used_sorry"], true, "{looped_whole}");
        assert!(
            looped_whole["sorry_decls"]
                .as_array()
                .is_some_and(|d| d.iter().any(|n| n == "loopF_refl")),
            "{looped_whole}"
        );
        // The file entrance applies the same predicate: the decl that uses the in-file
        // `:= sorry` lemma passes its strict check, is stored nowhere, and serves no hit on
        // the next run.
        let uses_sib_whole = check_file(&uses_sib_file)?;
        assert_eq!(uses_sib_whole["status"], "verified_modulo_sorry", "{uses_sib_whole}");
        assert_eq!(uses_sib_whole["clean_shards_cached"], 0, "no shard of that file is stored: {uses_sib_whole}");
        let uses_sib_again = check_file(&uses_sib_file)?;
        assert_eq!(uses_sib_again["shard_hits"], 0, "and serves no hit for it: {uses_sib_again}");
        drop(check_file);
        assert!(
            store.get_cached_action_no_hit_bump(&uses_sib_key, "trusted")?.is_none(),
            "the file entrance stores no trusted row for it either"
        );
        Ok(())
    }));
    let _ = fs::remove_dir_all(&tmp_dir);
    match res {
        Ok(r) => r,
        Err(p) => std::panic::resume_unwind(p),
    }
}

/// A file with `#eval` is clean for certification but not eligible for sharding, so it is
/// checked whole, and the single-file lookup has no expected kernel type hash for its
/// shards: it reads only `attested_kths`, which an ineligible file outside ambiguous scope
/// leaves empty, so no run of this arm can serve a row for them. The arm verifies such a
/// shard and publishes nothing for it, and reads (false, not_due), the policy pairing a
/// directory counts apart from a shortfall, on every warm run, where it once read
/// `partial` forever after a lease, a write and a read-back per theorem. The decl arm
/// serves the same theorem under the hash it computes itself and stores its own receipt
/// under the same key; a warm whole-file run leaves that row alone, so the next `--decl`
/// check is a cache hit. The trusted row count is the control on each step.
#[test]
fn whole_file_arm_reads_policy_for_a_shard_its_lookup_can_never_serve() -> Result<()> {
    let fixture_root = session_fixture_root();
    let _guard = crate::pack::tests::env_test_lock()
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let toolchain = include_str!("../../../../lean/lean-toolchain").trim();
    let tmp_dir = fixture_root.join(format!(
        "turbo_check_whole_lookup_{}_{}",
        std::process::id(),
        pack::next_tmp_id()
    ));
    let _ = fs::remove_dir_all(&tmp_dir);
    let proj = tmp_dir.join("proj");
    fs::create_dir_all(proj.join("Mod"))?;
    fs::write(proj.join("lean-toolchain"), format!("{toolchain}\n"))?;
    fs::write(
        proj.join("lakefile.toml"),
        "name = \"whole_lookup_pkg\"\ndefaultTargets = [\"Mod\"]\n\n[[lean_lib]]\nname = \"Mod\"\nglobs = [\"Mod.+\"]\n",
    )?;
    let evals_file = proj.join("Mod/Evals.lean");
    fs::write(&evals_file, "#eval (1 : Nat)\ntheorem evals_ok : 2 + 2 = 4 := rfl\n")?;

    let mut store = TurboStore::open(Some(&tmp_dir.join("cache")))?;
    let Ok((_ev, lean_bin)) = crate::pack::resolve_server_lean_env_and_bin(&store, toolchain, "")
    else {
        eprintln!("skipping whole-file policy class: no Lean toolchain");
        let _ = fs::remove_dir_all(&tmp_dir);
        return Ok(());
    };
    if !lean_bin.exists() && Command::new(&lean_bin).arg("--version").output().is_err() {
        eprintln!("skipping whole-file policy class: no working Lean binary");
        let _ = fs::remove_dir_all(&tmp_dir);
        return Ok(());
    }
    let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| -> Result<()> {
        let split = crate::splitter::split_lean_source(&fs::read_to_string(&evals_file)?, &[]);
        assert!(
            !split.eligible_for_sharding
                && !split.has_ambiguous_scope
                && split.hygiene.is_clean_for_certification()
                && split.shards.len() == 1,
            "fixture: one theorem in a certifiable file that is not eligible for sharding and not ambiguous"
        );
        let trusted_shard_rows = |store: &TurboStore| -> Result<i64> {
            Ok(store.conn.query_row(
                "SELECT COUNT(*) FROM actions WHERE kind = 'theorem_shard' AND status = 'completed' AND trust_domain = 'trusted'",
                [],
                |r| r.get(0),
            )?)
        };
        let check = |store: &mut TurboStore, warm: bool, decl: Option<&str>| {
            run_check_command_inner(
                store,
                warm,
                true,
                false,
                false,
                evals_file.clone(),
                decl.map(str::to_string),
                proj.clone(),
                None,
                false,
                None,
                false,
            )
        };
        let before = trusted_shard_rows(&store)?;
        let first = check(&mut store, true, None)?;
        assert_eq!(first["status"], "file_verified", "{first}");
        assert_eq!(first["shard_misses"], 1, "control: the shard was verified: {first}");
        assert_receipts_fields(&first, false, "not_due");
        assert_eq!(
            trusted_shard_rows(&store)?,
            before,
            "the arm publishes nothing for a shard its lookup can never serve: {first}"
        );
        // A cold run (`db_warm_on_open` false) reads no rows and reaches the same class.
        let cold = check(&mut store, false, None)?;
        assert_eq!(cold["status"], "file_verified", "{cold}");
        assert_receipts_fields(&cold, false, "not_due");
        assert_eq!(trusted_shard_rows(&store)?, before, "{cold}");

        // The decl arm stores its own receipt for the theorem.
        let decl_first = check(&mut store, true, Some("evals_ok"))?;
        assert_eq!(decl_first["status"], "theorem_verified", "{decl_first}");
        assert_receipts_fields(&decl_first, true, "stored");
        let with_decl_row = trusted_shard_rows(&store)?;
        assert_eq!(
            with_decl_row,
            before + 1,
            "control: the decl arm wrote its row: {decl_first}"
        );
        // A warm whole-file run still cannot serve it, still reads the policy class, and
        // leaves the row in place.
        let warm = check(&mut store, true, None)?;
        assert_eq!(warm["status"], "file_verified", "{warm}");
        assert_eq!(warm["shard_hits"], 0, "{warm}");
        assert_receipts_fields(&warm, false, "not_due");
        assert_eq!(
            trusted_shard_rows(&store)?,
            with_decl_row,
            "a warm whole-file run does not evict a row it can neither serve nor replace: {warm}"
        );
        let decl_again = check(&mut store, true, Some("evals_ok"))?;
        assert_eq!(
            decl_again["status"], "theorem_cache_hit",
            "the decl arm serves its own receipt after a whole-file run: {decl_again}"
        );
        Ok(())
    }));
    let _ = fs::remove_dir_all(&tmp_dir);
    match res {
        Ok(r) => r,
        Err(p) => std::panic::resume_unwind(p),
    }
}

/// The parallel arm's `publishable`, as it builds it from its verifies: each key with its
/// shard, in order.
fn parallel_publishable_of<'s>(
    keys: &[String],
    shards: &'s [crate::splitter::TheoremShard],
) -> Vec<(String, &'s crate::splitter::TheoremShard, i64)> {
    keys.iter().cloned().zip(shards).map(|(k, s)| (k, s, 1)).collect()
}

/// The kernel type hash a minted receipt carries, if any.
fn minted_kernel_type_hash(receipt: &[u8]) -> Result<Option<String>> {
    let receipt: serde_json::Value = serde_json::from_slice(receipt)?;
    Ok(receipt["kernel_type_hash"].as_str().map(str::to_string))
}

/// The parallel arm's deferral (an `--emit-olean` run under a digest-bearing kernel), through
/// the publish helper the arm calls, with no toolchain. The caller publishes the deferral after
/// its kernel verdict, so the stored answer reads the mint. A receipt minted with no kernel
/// type hash is one the single-file lookup never serves (it reads the hash from
/// `attested_kths` alone), so the arm reads (false, partial), and the receipt is still
/// deferred; the control, with a hash for every key, reads (true, stored). A degraded split
/// hands the helper nothing, and the skip decides as before.
#[test]
fn parallel_deferral_reads_partial_for_a_receipt_with_no_kernel_type_hash() -> Result<()> {
    use super::single_file::publish_parallel_verified;
    // The fixture root binds before the env lock: its first use takes the lock.
    let fixture_root = session_fixture_root();
    let _guard = crate::pack::tests::env_test_lock()
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let dir = fixture_root.join(format!(
        "turbo_parallel_deferral_{}_{}",
        std::process::id(),
        pack::next_tmp_id()
    ));
    let _ = fs::remove_dir_all(&dir);
    let mut store = TurboStore::open(Some(&dir.join("store")))?;
    let toolchain = "leanprover/lean4:v4.36.0";
    let split = split_lean_source(
        "namespace ParDefer\ntheorem a : True := True.intro\ntheorem b : True := True.intro\nend ParDefer\n",
        &[],
    );
    assert_eq!(split.shards.len(), 2, "fixture: two shards");
    let keys = ["par-defer-shard-a".to_string(), "par-defer-shard-b".to_string()];
    let every: HashMap<String, String> = keys
        .iter()
        .enumerate()
        .map(|(i, k)| (k.clone(), format!("{}", i + 1).repeat(64)))
        .collect();
    let mut one_missing = every.clone();
    one_missing.remove(&keys[1]);
    let defer = |store: &mut TurboStore, kths: &HashMap<String, String>| -> Result<_> {
        let mut deferred = Vec::new();
        let receipts = publish_parallel_verified(
            store,
            toolchain,
            &[],
            kths,
            parallel_publishable_of(&keys, &split.shards),
            Some(&mut deferred),
            false,
        )?;
        Ok((receipts, deferred))
    };

    let (receipts, deferred) = defer(&mut store, &every)?;
    assert_eq!(
        receipts,
        (true, ReceiptsPersistence::Stored),
        "control: every deferred receipt carries the hash its lookup reads"
    );
    assert_eq!(deferred.len(), 2);

    let (receipts, deferred) = defer(&mut store, &one_missing)?;
    assert_eq!(
        receipts,
        (false, ReceiptsPersistence::Partial),
        "a deferred receipt with no kernel type hash is never served, so it is not stored"
    );
    assert_eq!(deferred.len(), 2, "the receipt with no hash is still deferred");
    assert_eq!(deferred[0].engine_key, keys[0]);
    assert_eq!(deferred[1].engine_key, keys[1]);
    assert_eq!(minted_kernel_type_hash(&deferred[0].receipt)?, every.get(&keys[0]).cloned());
    assert_eq!(
        minted_kernel_type_hash(&deferred[1].receipt)?,
        None,
        "fixture: the receipt for the key with no hash carries none"
    );
    for key in &keys {
        assert!(!store.has_theorem_shard(key), "a deferral writes no row; its caller does");
    }

    let mut deferred = Vec::new();
    assert_eq!(
        publish_parallel_verified(
            &mut store,
            toolchain,
            &[],
            &every,
            Vec::new(),
            Some(&mut deferred),
            true
        )?,
        (false, ReceiptsPersistence::SkippedDegraded),
        "a degrade defers nothing and reads the skip"
    );
    assert!(deferred.is_empty());
    drop(store);
    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

/// The parallel arm's batch publish, through the publish helper the arm calls, with no
/// toolchain. Every row lands either way. A receipt minted with no kernel type hash is one the
/// single-file lookup never serves, so the arm reads (false, partial), and the lookup's own test
/// (`rows_lookup_would_not_serve`) agrees: it serves every row of the control, which reads
/// (true, stored), and all but that one row here. A degraded split hands the helper nothing,
/// and the skip decides as before.
#[test]
fn parallel_batch_reads_partial_for_a_receipt_with_no_kernel_type_hash() -> Result<()> {
    use super::single_file::publish_parallel_verified;
    // The fixture root binds before the env lock: its first use takes the lock.
    let fixture_root = session_fixture_root();
    let _guard = crate::pack::tests::env_test_lock()
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let dir = fixture_root.join(format!(
        "turbo_parallel_batch_{}_{}",
        std::process::id(),
        pack::next_tmp_id()
    ));
    let _ = fs::remove_dir_all(&dir);
    let mut store = TurboStore::open(Some(&dir.join("store")))?;
    let toolchain = "leanprover/lean4:v4.36.0";
    let split = split_lean_source(
        "namespace ParBatch\ntheorem a : True := True.intro\ntheorem b : True := True.intro\nend ParBatch\n",
        &[],
    );
    assert_eq!(split.shards.len(), 2, "fixture: two shards");
    // Each case writes its own keys, so no case reads a row another one wrote.
    let keys_of = |case: &str| -> Vec<String> {
        ["a", "b"].iter().map(|s| format!("par-batch-{case}-{s}")).collect()
    };
    let hashes_of = |keys: &[String]| -> HashMap<String, String> {
        keys.iter()
            .enumerate()
            .map(|(i, k)| (k.clone(), format!("{}", i + 1).repeat(64)))
            .collect()
    };
    let not_served = |store: &TurboStore, keys: &[String], kths: &HashMap<String, String>| {
        let rows: Vec<(&str, &str, Option<&str>)> = keys
            .iter()
            .zip(&split.shards)
            .map(|(k, s)| (k.as_str(), s.decl_name(), kths.get(k).map(String::as_str)))
            .collect();
        rows_lookup_would_not_serve(store, &rows, false, &dir)
    };

    let control = keys_of("control");
    let every = hashes_of(&control);
    let receipts = publish_parallel_verified(
        &mut store,
        toolchain,
        &[],
        &every,
        parallel_publishable_of(&control, &split.shards),
        None,
        false,
    )?;
    assert_eq!(receipts, (true, ReceiptsPersistence::Stored), "control: every row carries its hash");
    for key in &control {
        assert!(store.has_theorem_shard(key), "control: the batch row landed");
    }
    assert_eq!(
        not_served(&store, &control, &every),
        0,
        "control: the lookup's own test serves every row the stored answer claims"
    );

    let shortfall = keys_of("missing");
    let mut one_missing = hashes_of(&shortfall);
    one_missing.remove(&shortfall[1]);
    let receipts = publish_parallel_verified(
        &mut store,
        toolchain,
        &[],
        &one_missing,
        parallel_publishable_of(&shortfall, &split.shards),
        None,
        false,
    )?;
    assert_eq!(
        receipts,
        (false, ReceiptsPersistence::Partial),
        "a published receipt with no kernel type hash is never served, so it is not stored"
    );
    for key in &shortfall {
        assert!(store.has_theorem_shard(key), "the row with no hash is still published");
    }
    assert_eq!(
        not_served(&store, &shortfall, &one_missing),
        1,
        "the lookup's own test leaves exactly that row unserved"
    );

    assert_eq!(
        publish_parallel_verified(&mut store, toolchain, &[], &every, Vec::new(), None, true)?,
        (false, ReceiptsPersistence::SkippedDegraded),
        "a degrade publishes nothing and reads the skip"
    );
    drop(store);
    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

/// The sharded modulo-sorry arm's clean batch as it mints it: each receipt under the kernel
/// type hash its key's lookup reads, when there is one.
fn sharded_clean_batch_of(
    keys: &[String],
    shards: &[crate::splitter::TheoremShard],
    kths: &HashMap<String, String>,
) -> Result<Vec<(String, String, Vec<u8>, i64)>> {
    keys.iter()
        .zip(shards)
        .map(|(k, s)| {
            let receipt = make_attested_shard_receipt_bytes(
                s.decl_name(),
                &s.prefix_env_hash,
                &s.stmt_hash,
                &s.proof_hash,
                db::now_unix(),
                kths.get(k).map(String::as_str),
            )?;
            Ok((k.clone(), s.decl_name().to_string(), receipt, 1))
        })
        .collect()
}

/// The sharded modulo-sorry arm's publish and stored answer, through the helpers the arm
/// calls, with no toolchain. Its clean receipts all land either way. A clean receipt minted
/// with no kernel type hash is one the single-file lookup never serves, so the publish
/// reports it, the arm's answer reads (false, partial) where its classes alone read
/// (true, stored), and the clean word says "NOT persisted"; the lookup's own test
/// (`rows_lookup_would_not_serve`) agrees. The control, with a hash for every key, reads
/// (true, stored) and "cached". The flag moves no state that already claims no store: a
/// policy verify beside it still reads (false, not_due), an uncertified one (false, partial),
/// and a degrade, which mints nothing, still reads the skip.
#[test]
fn sharded_modulo_arm_reads_partial_for_a_clean_receipt_with_no_kernel_type_hash() -> Result<()> {
    use super::single_file::{
        publish_sharded_clean_receipts, sharded_clean_word, sharded_receipts_outcome,
    };
    use ReceiptsPersistence::{NotDue, Partial, SkippedDegraded, Stored};
    // The fixture root binds before the env lock: its first use takes the lock.
    let fixture_root = session_fixture_root();
    let _guard = crate::pack::tests::env_test_lock()
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let dir = fixture_root.join(format!(
        "turbo_sharded_modulo_clean_{}_{}",
        std::process::id(),
        pack::next_tmp_id()
    ));
    let _ = fs::remove_dir_all(&dir);
    let mut store = TurboStore::open(Some(&dir.join("store")))?;
    let toolchain = "leanprover/lean4:v4.36.0";
    let split = split_lean_source(
        "namespace ModClean\ntheorem a : True := True.intro\ntheorem b : True := True.intro\nend ModClean\n",
        &[],
    );
    assert_eq!(split.shards.len(), 2, "fixture: two shards");
    // Each case writes its own keys, so no case reads a row another one wrote.
    let keys_of = |case: &str| -> Vec<String> {
        ["a", "b"].iter().map(|s| format!("mod-clean-{case}-{s}")).collect()
    };
    let hashes_of = |keys: &[String]| -> HashMap<String, String> {
        keys.iter()
            .enumerate()
            .map(|(i, k)| (k.clone(), format!("{}", i + 1).repeat(64)))
            .collect()
    };
    let not_served = |store: &TurboStore, keys: &[String], kths: &HashMap<String, String>| {
        let rows: Vec<(&str, &str, Option<&str>)> = keys
            .iter()
            .zip(&split.shards)
            .map(|(k, s)| (k.as_str(), s.decl_name(), kths.get(k).map(String::as_str)))
            .collect();
        rows_lookup_would_not_serve(store, &rows, false, &dir)
    };
    let degraded = false;

    let control = keys_of("control");
    let every = hashes_of(&control);
    let batch = sharded_clean_batch_of(&control, &split.shards, &every)?;
    let left = publish_sharded_clean_receipts(&mut store, toolchain, &batch, &every)?;
    assert!(!left, "control: every clean receipt carries the hash its lookup reads");
    assert_eq!(sharded_receipts_outcome(2, 0, 0, degraded, left), (true, Stored));
    assert_eq!(sharded_clean_word(degraded || left, 2), "cached");
    for key in &control {
        assert!(store.has_theorem_shard(key), "control: the clean row landed");
    }
    assert_eq!(
        not_served(&store, &control, &every),
        0,
        "control: the lookup's own test serves every row the stored answer claims"
    );

    let shortfall = keys_of("missing");
    let mut one_missing = hashes_of(&shortfall);
    one_missing.remove(&shortfall[1]);
    let batch = sharded_clean_batch_of(&shortfall, &split.shards, &one_missing)?;
    let left = publish_sharded_clean_receipts(&mut store, toolchain, &batch, &one_missing)?;
    assert!(left, "a clean receipt with no kernel type hash is one the lookup never serves");
    assert_eq!(
        receipts_outcome_by_classes(true, false, false, degraded),
        (true, Stored),
        "fixture: the classes alone read stored"
    );
    assert_eq!(
        sharded_receipts_outcome(2, 0, 0, degraded, left),
        (false, Partial),
        "so the arm's answer is not stored"
    );
    assert_eq!(sharded_clean_word(degraded || left, 2), "NOT persisted");
    for key in &shortfall {
        assert!(store.has_theorem_shard(key), "the row with no hash is still published");
    }
    assert_eq!(
        not_served(&store, &shortfall, &one_missing),
        1,
        "the lookup's own test leaves exactly that row unserved"
    );

    assert_eq!(
        sharded_receipts_outcome(2, 0, 1, false, true),
        (false, NotDue),
        "a policy verify beside it still reads the policy pairing"
    );
    assert_eq!(sharded_receipts_outcome(2, 1, 0, false, true), (false, Partial));
    assert_eq!(sharded_receipts_outcome(2, 0, 0, true, false), (false, SkippedDegraded));
    assert_eq!(sharded_receipts_outcome(0, 0, 0, false, false), (true, NotDue));
    assert!(
        !publish_sharded_clean_receipts(&mut store, toolchain, &[], &every)?,
        "a degrade mints no clean batch, so its publish reports nothing"
    );
    drop(store);
    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

/// The remote fall-back warning stays one line whatever its cause holds: it quotes only the
/// first non-empty line, cut on a char boundary, an empty reply error gives way to the first
/// line of stderr, and no cause is named when there is none.
#[test]
fn remote_fall_back_line_quotes_one_bounded_line() {
    let subject = Path::new("Demo.lean");
    let head = "[turbo-lean] warning: remote check for `Demo.lean` left no verdict to use";
    let quoted = |line: &str| -> String {
        line.strip_prefix(head)
            .and_then(|rest| rest.strip_prefix(" ("))
            .and_then(|rest| rest.strip_suffix("), so it verifies locally"))
            .unwrap_or_else(|| panic!("not a fall-back line with a cause: {line}"))
            .to_string()
    };

    let dump = "\n  Demo.lean:3:2: error: unsolved goals\n⊢ 1 = 2\nDemo.lean:9:0: error: more\n";
    let line = remote_verify_fell_back_line(subject, dump);
    assert_eq!(quoted(&line), "Demo.lean:3:2: error: unsolved goals", "{line}");

    let long = format!("a{}", "é".repeat(FELL_BACK_CAUSE_MAX_BYTES));
    let line = remote_verify_fell_back_line(subject, &long);
    let cut = quoted(&line);
    assert_eq!(
        cut,
        format!("a{}", "é".repeat((FELL_BACK_CAUSE_MAX_BYTES - 1) / 2)),
        "the cause is cut to the cap on a char boundary"
    );
    assert!(cut.len() <= FELL_BACK_CAUSE_MAX_BYTES);

    assert_eq!(
        remote_verify_fell_back_line(subject, " \n\t\n"),
        format!("{head}, so it verifies locally"),
        "an empty cause names none"
    );

    assert_eq!(
        not_ok_reply_cause(Some(""), "remote: out of memory\nmore output"),
        "the reply was not ok: remote: out of memory",
        "an empty reply error gives way to the first line of stderr"
    );
    assert_eq!(
        not_ok_reply_cause(Some("shard timed out\nsecond line"), "ignored"),
        "the reply was not ok: shard timed out"
    );
    assert_eq!(not_ok_reply_cause(Some("  \n"), ""), "the reply was not ok");
    assert_eq!(not_ok_reply_cause(None, ""), "the reply was not ok");
}
