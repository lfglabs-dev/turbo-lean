import TurboLean.ProvedRuns

/-
  TurboLean.Proofs.ProvedRunsProofs:
  Re-exports the Pillar 2 (`audit-spec --kernel --proved-runs`) soundness, line-lock drift
  rejection, and two-sided mutant-kill theorems into `TurboLean.Proofs` for
  `TurboLean.Proofs.AxiomAudit` and `audit-spec --policy strict-proofs`.
-/

namespace TurboLean.Proofs

theorem provedRuns_certificate_sound_bridge
    (env : TurboLean.ProvedRuns.ProvedRunsEnv)
    (slices : List TurboLean.ProvedRuns.DiskSlice)
    (pins : List TurboLean.ProvedRuns.TrustedPin)
    (reachableSet : List String)
    (h_ok : TurboLean.ProvedRuns.verifyProvedRunsCertificate env slices pins reachableSet = true) :
    env.entryRoots ≠ [] ∧
    (∀ d ∈ env.decls, d.unwaiverable = []) ∧
    (∀ c, TurboLean.ProvedRuns.ExecReachable env c →
      ∃ d, TurboLean.ProvedRuns.lookupDecl env.decls c = some d ∧
        d.unwaiverable = [] ∧
        (∀ k ∈ d.trustBoundaries,
          ∃ pin ∈ pins, TurboLean.ProvedRuns.pinMatchesDecl slices d k pin = true)) ∧
    (∀ pin ∈ pins, TurboLean.ProvedRuns.pinFreshOnDisk slices pin = true) ∧
    (∀ tp ∈ env.twinPairs, TurboLean.ProvedRuns.twinPairBridged env tp = true) :=
  TurboLean.ProvedRuns.verifyProvedRunsCertificate_sound env slices pins reachableSet h_ok

theorem provedRuns_line_lock_rejects_drift_bridge
    (slices : List TurboLean.ProvedRuns.DiskSlice)
    (d : TurboLean.ProvedRuns.ProvedRunsDecl)
    (k : TurboLean.ProvedRuns.TrustBoundaryKind)
    (pin : TurboLean.ProvedRuns.TrustedPin)
    (h_drift :
      d.declLine < pin.startLine ∨
      pin.endLine < d.declLine ∨
      ∀ s ∈ slices,
        s.relFile = pin.relFile →
        s.startLine = pin.startLine →
        s.endLine = pin.endLine →
        s.actualHash ≠ pin.expectedHash) :
    TurboLean.ProvedRuns.pinMatchesDecl slices d k pin = false :=
  TurboLean.ProvedRuns.pinMatchesDecl_rejects_line_or_hash_drift slices d k pin h_drift

theorem provedRuns_mutant_ignore_csimp_killed_bridge :
    TurboLean.ProvedRuns.mutantVerifyIgnoreCSimp
      TurboLean.ProvedRuns.csimpHijackWitnessEnv [] [] ["main", "safeSpec"] = true ∧
    TurboLean.ProvedRuns.ExecReachable
      TurboLean.ProvedRuns.csimpHijackWitnessEnv "evilExtern" ∧
    TurboLean.ProvedRuns.verifyProvedRunsCertificate
      TurboLean.ProvedRuns.csimpHijackWitnessEnv [] [] ["main", "safeSpec"] = false ∧
    TurboLean.ProvedRuns.verifyProvedRunsCertificate
      TurboLean.ProvedRuns.csimpHijackWitnessEnv [] []
      ["main", "safeSpec", "evilExtern", "fakeCSimpThm"] = false :=
  TurboLean.ProvedRuns.mutant_ignore_csimp_killed

theorem provedRuns_mutant_ignore_lcnf_impl_killed_bridge :
    TurboLean.ProvedRuns.mutantVerifyIgnoreLcnfImpl
      TurboLean.ProvedRuns.lcnfImplHijackWitnessEnv [] []
      ["exportedApi", "instHashable"] = true ∧
    TurboLean.ProvedRuns.ExecReachable
      TurboLean.ProvedRuns.lcnfImplHijackWitnessEnv "rawUnsafeHash" ∧
    TurboLean.ProvedRuns.verifyProvedRunsCertificate
      TurboLean.ProvedRuns.lcnfImplHijackWitnessEnv [] []
      ["exportedApi", "instHashable"] = false ∧
    TurboLean.ProvedRuns.verifyProvedRunsCertificate
      TurboLean.ProvedRuns.lcnfImplHijackWitnessEnv [] []
      ["exportedApi", "instHashable", "dictFastHash", "rawUnsafeHash"] = false :=
  TurboLean.ProvedRuns.mutant_ignore_lcnf_impl_killed

theorem provedRuns_mutant_unlocked_pin_killed_bridge :
    let driftedDecl : TurboLean.ProvedRuns.ProvedRunsDecl := {
      name := "ffiHash", relFile := "FFI.lean", declLine := 13,
      directDeps := [], lcnfIrDeps := [], implByTarget := none,
      unwaiverable := [], trustBoundaries := [.externAttr]
    }
    let lockedPin : TurboLean.ProvedRuns.TrustedPin := {
      declName := "ffiHash", kind := .externAttr, relFile := "FFI.lean",
      startLine := 10, endLine := 12, expectedHash := "blake3:1001"
    }
    let liveSlice : TurboLean.ProvedRuns.DiskSlice := {
      relFile := "FFI.lean", startLine := 10, endLine := 12,
      actualHash := "blake3:9999", mentionedDecls := ["ffiHash"]
    }
    TurboLean.ProvedRuns.mutantPinMatchesUnlocked driftedDecl .externAttr lockedPin = true ∧
    TurboLean.ProvedRuns.pinMatchesDecl [liveSlice] driftedDecl .externAttr lockedPin = false :=
  TurboLean.ProvedRuns.mutant_unlocked_pin_killed

theorem provedRuns_mutant_ignore_twins_killed_bridge :
    TurboLean.ProvedRuns.mutantVerifyIgnoreTwins
      TurboLean.ProvedRuns.disconnectedTwinsWitnessEnv [] [] ["verifyBlock"] = true ∧
    TurboLean.ProvedRuns.verifyProvedRunsCertificate
      TurboLean.ProvedRuns.disconnectedTwinsWitnessEnv [] [] ["verifyBlock"] = false ∧
    TurboLean.ProvedRuns.verifyProvedRunsCertificate
      { TurboLean.ProvedRuns.disconnectedTwinsWitnessEnv with
        equivBridges := [("verifyBlock", "verifyBlockLegacy")] }
      [] [] ["verifyBlock"] = true :=
  TurboLean.ProvedRuns.mutant_ignore_twins_killed

/-! ## W1.5-CSIMP-A: augmented-root ProvedRuns closure covers all original roots

Adding candidate `@[csimp]` endpoints and their equivalence proofs to `entryRoots` — leaving
every other `ProvedRunsEnv` field fixed — is a monotone extension: `oneStepTargets` is
unchanged, so the augmented closure admits every declaration executably reachable from the
original roots. -/

theorem oneStepTargets_entryRoots_congr (env : TurboLean.ProvedRuns.ProvedRunsEnv)
    (roots' : List String) (nm : String) :
    TurboLean.ProvedRuns.oneStepTargets { env with entryRoots := roots' } nm =
      TurboLean.ProvedRuns.oneStepTargets env nm := rfl

/-- Coverage premise for any re-rooting; discharged for `.eraseDups` roots by `List.mem_eraseDups`. -/
theorem entryRoots_cover_eraseDups {base extra : List String} :
    ∀ r ∈ base, r ∈ (base ++ extra).eraseDups :=
  fun _ hr => List.mem_eraseDups.mpr (List.mem_append.mpr (Or.inl hr))

/-- Monotone coverage over any `roots'` keeping all original roots: `oneStepTargets` ignores
    `entryRoots`, so executable reachability from the original roots carries over verbatim. -/
theorem execReachable_entryRoots_mono (env : TurboLean.ProvedRuns.ProvedRunsEnv)
    (roots' : List String) (h_cover : ∀ r ∈ env.entryRoots, r ∈ roots')
    {c : String} (h : TurboLean.ProvedRuns.ExecReachable env c) :
    TurboLean.ProvedRuns.ExecReachable
      ({ env with entryRoots := roots' } : TurboLean.ProvedRuns.ProvedRunsEnv) c := by
  induction h with
  | root hr => exact .root (h_cover _ hr)
  | step _ hv ih => exact .step ih (by rw [oneStepTargets_entryRoots_congr]; exact hv)

theorem execReachable_augmented_covers (env : TurboLean.ProvedRuns.ProvedRunsEnv)
    (extra : List String) {c : String} (h : TurboLean.ProvedRuns.ExecReachable env c) :
    TurboLean.ProvedRuns.ExecReachable
      ({ env with entryRoots := env.entryRoots ++ extra } : TurboLean.ProvedRuns.ProvedRunsEnv) c :=
  execReachable_entryRoots_mono env (env.entryRoots ++ extra)
    (fun _ hr => List.mem_append.mpr (Or.inl hr)) h

theorem augmented_entryRoots_cover_original (env : TurboLean.ProvedRuns.ProvedRunsEnv)
    (extra : List String) :
    ∀ r ∈ env.entryRoots,
      r ∈ ({ env with entryRoots := env.entryRoots ++ extra } : TurboLean.ProvedRuns.ProvedRunsEnv).entryRoots :=
  fun _ hr => List.mem_append.mpr (Or.inl hr)

/-- Reusing `verifyProvedRunsCertificate` on the augmented environment inherits its full
    soundness: every declaration executably reachable from the ORIGINAL roots is still admitted
    with zero unwaiverable bypasses and line-locked pins for every trust boundary. -/
theorem augmented_certificate_admits_original_reachable
    (env : TurboLean.ProvedRuns.ProvedRunsEnv) (extra : List String)
    (slices : List TurboLean.ProvedRuns.DiskSlice) (pins : List TurboLean.ProvedRuns.TrustedPin)
    (reachableSet : List String)
    (h_ok : TurboLean.ProvedRuns.verifyProvedRunsCertificate
      ({ env with entryRoots := env.entryRoots ++ extra } : TurboLean.ProvedRuns.ProvedRunsEnv)
      slices pins reachableSet = true)
    (c : String) (h_reach : TurboLean.ProvedRuns.ExecReachable env c) :
    ∃ d, TurboLean.ProvedRuns.lookupDecl env.decls c = some d ∧ d.unwaiverable = [] ∧
      ∀ k ∈ d.trustBoundaries, ∃ pin ∈ pins,
        TurboLean.ProvedRuns.pinMatchesDecl slices d k pin = true := by
  have h_aug := execReachable_augmented_covers env extra h_reach
  have h_sound := TurboLean.ProvedRuns.verifyProvedRunsCertificate_sound
    ({ env with entryRoots := env.entryRoots ++ extra } : TurboLean.ProvedRuns.ProvedRunsEnv)
    slices pins reachableSet h_ok
  exact h_sound.2.2.1 c h_aug

end TurboLean.Proofs
