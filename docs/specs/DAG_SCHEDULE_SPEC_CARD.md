# TL-04 — DAG schedule admission

Repository: `Th0rgal/turbo-lean`. Integration base (`sync_commit`):
`a12eab728b13933fe64d055145c47074330ed6ba`. Covered files in this change:
`lean/TurboLean/Contracts/DagSchedule.lean`, `crates/turbo-lean/src/dag_scheduler.rs`
and `crates/turbo-lean/src/module_builder/publish.rs`.

- **Proved:** `validateSchedulePlan_sound` gives duplicate freedom, both directions
  of ID membership and strict index order for every internal dependency. Weights
  do not affect admission. `strictlyBefore_iff` covers the scalar Lean gate for
  machine positions and the natural-number comparison beyond that range.
  `validateSchedulePlan_no_self_loop` and `validateSchedulePlan_no_two_cycle`
  show self-loops and 2-cycles make admission impossible. `admitSchedulePlan_sound`
  certifies candidate-or-fallback admission, and `admitSchedulePlan_self_loop_none`
  shows cyclic self-loop graphs reject both candidate and fallback plans.
- **Executable witnesses:** with `1` importing external `0` and `2` importing `1`,
  `[1, 2]` passes; `[2, 1]`, `[1]`, `[1, 2, 2]` fail; `admitSchedulePlan` picks
  fallback `[1, 2]` over `[2, 1]` and rejects `[⟨1, [1], 1⟩]`. Rust also
  rejects phantom IDs, checks all six orders on all 512 three-node graphs, and
  verifies out-degree tie-breaking and `simulate_bounded_makespan` over sparse/zero/saturated IDs.
- **Trusted, not proved:** Rust extracts module and shared-library edges, indexes
  positions and checks coverage and uniqueness. It calls the compiled Lean
  `verifyDagScheduleStep` for each internal edge, not the whole Lean list function.
  The Rust traversal, FFI, out-degree tie-breaker, bounded makespan simulator,
  and equivalence to the list model remain unchecked by Lean.
  A rejected proposal triggers independent validation of the lexicographic fallback.
- **Outside scope:** worker completion order, artifact validity and speedup. The
  plan prioritizes ready work by critical-path level then distinct out-degree; existing
  readiness checks still control dispatch. Bounded-worker simulations compare against
  lexicographic order on synthetic DAGs rather than a measured cold build.
