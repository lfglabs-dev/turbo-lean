# Final Acceptance Benchmark Receipt — `turbo-lean` (Th0rgal/turbo-lean, `lfglabs-dev/turbo-lean`)

**Corpus**: `leanprover-community/batteries` tag **`v4.37.0`** (commit `18769424d1fbdc9c879be31a1c59d2f3aa5622b1`), `lean-toolchain` pinned to **`leanprover/lean4:v4.37.1`**, **205 library modules** (`Batteries.lean` root + 204 modules), default `lake build` scope (`Batteries` library + `runLinter` exe).

**Tool under test**: `turbo-lean 0.1.0 (efd6fe03)` at commit `efd6fe03522cd2f676fdb1356c85cb1290e4537c` ("fix(cone): model Batteries alias commands and widen on ambiguous targets (W1.5-CONE-FRESH) #942"), built `cargo build --release --bin turbo-lean` (rustc 1.101.0).

## 0. Environment

| Item | Value |
| --- | --- |
| VM | `leanci:xlarge`, 16 vCPU (no SMT: 1 thread/core), AMD Ryzen 9 9950X 16-Core @ base clocks |
| RAM | 62 GiB total, no swap |
| Kernel | Linux 7.3.7 (x86_64) |
| Lean toolchain | `leanprover/lean4:v4.37.1` (Lean 4.37.1, commit 6be762c4573d467cf3159beda61a8e74cc269a36) via user-local `ELAN_HOME=/tmp/bench/elan` |
| Lake | Lake 5.0.0-src+6be762c (Lean version 4.37.1) |
| turbo-lean | 0.1.0 (efd6fe03), release build |
| Date | 2026-12-26 |

### Methodology notes (read first)

- **Parallelism (`j=16`)**: at these exact pinned versions **neither `lake` (5.0.0) nor `turbo-lean build` accepts a `-j`/`--jobs` flag** (`lake -j 16` → `error: unknown short option '-j'`; `turbo-lean build -j 16` → clap error). The canonical in-repo harness (`scripts/bench_cold_build_vs_lake.py`) passes parallelism via env: lake arms ran with `LEAN_NUM_THREADS=16`, turbo arms with `TURBO_LEAN_JOBS=16`; both default to 16-way scheduling on this 16-vCPU host, so the `j=16` requirement is honored through the sanctioned mechanism.
- **Interleaving**: primary scenarios ran `N=5` interleaved trials (lake arm then turbo arm(s) back-to-back per trial), as specified.
- **`/usr/bin/time -v`**: GNU time 1.9 wraps **every** trial; wall/user/sys from its rusage accounting; **peak RSS is the largest single process** (ru_maxrss semantics), not the sum of the tree.
- **Effective parallelism** = median(`user+sys`)/median(`wall`).
- **"Cold"** = clean `.lake/build` + fresh CAS dir; OS page cache is NOT dropped (no root); `free -h` showed ~10 GiB buff/cache during runs.
- **Lake local artifact cache**: Lake 5.0.0's `LAKE_ARTIFACT_CACHE=true` + `LAKE_CACHE_DIR=/tmp/bench/lake_cache` (411 MiB, populated by an untimed warm lake build) is used for the Warm C4 lake arm — mirroring the repo's own canonical harness.
- **turbo-lean invocation**: canonical fast-local form `turbo-lean --cache-dir <CAS> build --no-daemon --no-telemetry --json` (plus `--audit` for the audited arm), env `SANDBOXED_ALLOW_RAW_LAKE=1 TURBO_LEAN_JOBS=16`.
- **Project policy (`/tmp/bench/batteries/turbo-lean.toml`)**: the canonical policy from the repo's own harness — `[axioms] allow=["lcProof"]`, `[unsafe]/[implemented_by]/[csimp] allow=["*"]` — plus two additions **required to build all 205 modules at this pin** (rationale inline): `Lake.*` axioms (KernelGate rejects Lake-internal axioms in the `runLinter` exe cone, which is part of default `lake build` scope) and `[hygiene] negative_control_modules = ["Batteries", "Batteries.Tactic.DoCommand", "Batteries.Util.Eval"]` (the hygiene scanner flags `Batteries/Util/Eval.lean` L52 `axioms.contains ``sorryAx`` as a sorry token — a scanner false-positive on a pure code reference; as a root-package module it would otherwise fail the audit-materialization gate; waived modules are still compiled + kernel-audited every build but never cached/sidecar'd).
- **Source tree integrity**: batteries source files are byte-identical to upstream `v4.37.0` outside the two sanctioned A/B proof toggles (reverted cleanly; `git diff` = only `lean-toolchain` pin + `turbo-lean.toml`).
- **Documented flake**: during the first (aborted) master pass, one audit-materialization gate failure occurred — `A1ablzyg` t2 rejected `Batteries.CodeAction.Misc` with `dep_trace_fresh=false` (all other gate fields clean) and passed on immediate retest, i.e. a nondeterministic freshness race in the gate, not a deterministic failure. The resumed suite below re-ran the full zygote ablation with a retry-on-flake wrapper and completed **all trials with zero retries** (1 flake in 1 + 3 attempts of that scenario).

## 1. Headline results

| scenario | arm | N | median wall (s) | IQR (s) | eff. par | peak RSS |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| Cold C0 (clean tree + fresh cache) | lake_cold | 5 | 8.97 | 8.96–9.18 | 12.2× | 1627 MiB |
| Cold C0 | turbo_cold | 5 | 11.39 | 11.32–11.40 | 8.6× | 1629 MiB |
| Warm C4 (clean worktree, warm caches) | lake_c4 | 5 | 0.13 | 0.13–0.13 | 0.8× | 129 MiB |
| Warm C4 | turbo_c4 | 5 | 2.82 | 2.80–2.86 | 1.7× | 1627 MiB |
| No-op C5 (reconciled) | lake_noop_reconciled | 3 | 0.13 | 0.13–0.13 | 0.7× | 129 MiB |
| No-op C5 (reconciled) | turbo_noop_reconciled | 3 | 2.55 | 2.52–2.55 | 1.7× | 1625 MiB |
| Incremental — foundational edit (Basic.lean) | lake_inc_basic | 5 | 7.87 | 7.77–7.89 | 11.1× | 736 MiB |
| Incremental — foundational edit | turbo_inc_basic | 5 | 2.77 | 2.75–2.78 | 1.7× | 1628 MiB |
| Incremental — foundational edit, audited | turbo_audit_basic | 5 | 5.86 | 5.85–5.86 | 1.6× | 1626 MiB |
| Incremental — leaf edit (Lemmas.lean) | lake_inc_lemmas | 5 | 7.66 | 7.57–7.76 | 11.2× | 734 MiB |
| Incremental — leaf edit | turbo_inc_lemmas | 5 | 2.75 | 2.72–2.81 | 1.6× | 1627 MiB |
| Incremental — leaf edit, audited | turbo_audit_lemmas | 5 | 5.71 | 5.68–5.83 | 1.6× | 1626 MiB |
| Part B: `check --decl List.swap_swap_flip` (reconciled tree, fresh CAS) | check_decl | 5 | 10.04 | 9.60–10.06 | 0.9× | 808 MiB |

**Goal §5 (fsync budget < 100 per cold build): NOT MET** — strace counted 6403 fsync+fdatasync calls on a cold C0 `turbo-lean build` (details in the fsync section below). All builds exited 0 with 205/205 modules compiled; Part B passed 5/5.

## Cold C0 — whole-package 205-module build (clean `.lake/build`, fresh CAS), N=5 interleaved, j=16

| arm | median wall (s) | IQR (s) | min–max (s) | median CPU user+sys (s) | eff. par | peak RSS | exit | raw per-trial walls (s) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | --- |
| lake_cold | 8.97 | 8.96–9.18 | 8.86–9.21 | 96.72 + 12.89 = 109.76 | 12.2× | 1627 MiB | all 0 | 8.86, 8.97, 9.21, 8.96, 9.18 |
| turbo_cold | 11.39 | 11.32–11.40 | 11.29–11.78 | 84.47 + 12.37 = 96.76 | 8.6× | 1629 MiB | all 0 | 11.78, 11.40, 11.32, 11.39, 11.29 |

## Ablation — Cold C0 with `TURBO_LEAN_BATCH_CAS_COMMIT=0` (PR #940 batched CAS commit disabled), N=3, j=16

| arm | median wall (s) | IQR (s) | min–max (s) | median CPU user+sys (s) | eff. par | peak RSS | exit | raw per-trial walls (s) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | --- |
| turbo_cold | 11.52 | 11.51–11.52 | 11.50–11.53 | 84.42 + 12.86 = 97.18 | 8.4× | 1631 MiB | all 0 | 11.52, 11.50, 11.53 |

## Ablation — Cold C0 with `TURBO_LEAN_BUILD_ZYGOTE=0` (PR #938 zygote disabled), N=3, j=16

| arm | median wall (s) | IQR (s) | min–max (s) | median CPU user+sys (s) | eff. par | peak RSS | exit | raw per-trial walls (s) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | --- |
| turbo_cold | 11.47 | 11.32–11.48 | 11.17–11.50 | 96.70 + 15.05 = 111.75 | 9.9× | 1631 MiB | all 0 | 11.17, 11.47, 11.50 |

## Warm C4 — clean worktree + warm caches (warm CAS `cas_warm` / warm Lake `LAKE_CACHE_DIR`), N=5 interleaved, j=16

| arm | median wall (s) | IQR (s) | min–max (s) | median CPU user+sys (s) | eff. par | peak RSS | exit | raw per-trial walls (s) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | --- |
| lake_c4 | 0.13 | 0.13–0.13 | 0.12–0.13 | 0.07 + 0.03 = 0.11 | 0.8× | 129 MiB | all 0 | 0.13, 0.13, 0.13, 0.13, 0.12 |
| turbo_c4 | 2.82 | 2.80–2.86 | 2.79–3.18 | 3.62 + 1.17 = 4.79 | 1.7× | 1627 MiB | all 0 | 2.86, 2.80, 2.79, 2.82, 3.18 |
| turbo_c4_seqrestore | 3.01 | 3.01–3.02 | 3.01–3.09 | 3.50 + 1.10 = 4.59 | 1.5× | 1628 MiB | all 0 | 3.02, 3.01, 3.01, 3.09, 3.01 |

## Warm C5 — no-op, alternating `lake build` / `turbo-lean build` without deleting `.lake/build`, N=5 interleaved, j=16

| arm | median wall (s) | IQR (s) | min–max (s) | median CPU user+sys (s) | eff. par | peak RSS | exit | raw per-trial walls (s) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | --- |
| lake_noop | 7.65 | 7.46–7.78 | 0.13–8.07 | 75.93 + 9.87 = 85.85 | 11.0× | 729 MiB | all 0 | 0.13, 8.07, 7.78, 7.65, 7.46 |
| turbo_noop | 2.74 | 2.72–2.76 | 2.71–2.77 | 3.37 + 1.14 = 4.51 | 1.6× | 1628 MiB | all 0 | 2.74, 2.76, 2.77, 2.71, 2.72 |

## Supplementary — reconciled same-tool no-ops (tool's own state up to date before its timed run), N=3 each, j=16

| arm | median wall (s) | IQR (s) | min–max (s) | median CPU user+sys (s) | eff. par | peak RSS | exit | raw per-trial walls (s) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | --- |
| lake_noop_reconciled | 0.13 | 0.13–0.13 | 0.13–0.13 | 0.06 + 0.02 = 0.09 | 0.7× | 129 MiB | all 0 | 0.13, 0.13, 0.13 |
| turbo_noop_reconciled | 2.55 | 2.52–2.55 | 2.50–2.56 | 3.24 + 1.00 = 4.30 | 1.7× | 1625 MiB | all 0 | 2.50, 2.55, 2.56 |

## Incremental edit — foundational: `Batteries/Data/List/Basic.lean` `headD_eq_head?` proof-body A/B toggle, N=5 interleaved, j=16

| arm | median wall (s) | IQR (s) | min–max (s) | median CPU user+sys (s) | eff. par | peak RSS | exit | raw per-trial walls (s) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | --- |
| lake_inc_basic | 7.87 | 7.77–7.89 | 1.03–7.89 | 77.40 + 9.95 = 87.32 | 11.1× | 736 MiB | all 0 | 1.03, 7.89, 7.89, 7.77, 7.87 |
| turbo_inc_basic | 2.77 | 2.75–2.78 | 2.72–3.30 | 3.45 + 1.13 = 4.58 | 1.7× | 1628 MiB | all 0 | 3.30, 2.77, 2.75, 2.78, 2.72 |
| turbo_audit_basic | 5.86 | 5.85–5.86 | 5.84–9.62 | 8.34 + 1.24 = 9.56 | 1.6× | 1626 MiB | all 0 | 9.62, 5.86, 5.86, 5.84, 5.85 |

## Incremental edit — leaf: `Batteries/Data/List/Lemmas.lean` `swap_swap_flip` proof-body A/B toggle, N=5 interleaved, j=16

| arm | median wall (s) | IQR (s) | min–max (s) | median CPU user+sys (s) | eff. par | peak RSS | exit | raw per-trial walls (s) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | --- |
| lake_inc_lemmas | 7.66 | 7.57–7.76 | 7.57–7.96 | 75.84 + 9.85 = 85.80 | 11.2× | 734 MiB | all 0 | 7.96, 7.76, 7.57, 7.57, 7.66 |
| turbo_inc_lemmas | 2.75 | 2.72–2.81 | 2.72–4.69 | 3.39 + 1.15 = 4.55 | 1.6× | 1627 MiB | all 0 | 4.69, 2.75, 2.72, 2.72, 2.81 |
| turbo_audit_lemmas | 5.71 | 5.68–5.83 | 5.66–9.52 | 8.20 + 1.23 = 9.41 | 1.6× | 1626 MiB | all 0 | 9.52, 5.66, 5.68, 5.71, 5.83 |

## Part B — `check --decl List.swap_swap_flip` on the reconciled tree (fresh CAS per trial, imports pre-built by the A4 post-reconcile), 5 trials

| arm | median wall (s) | IQR (s) | min–max (s) | median CPU user+sys (s) | eff. par | peak RSS | exit | raw per-trial walls (s) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | --- |
| check_decl | 10.04 | 9.60–10.06 | 9.57–10.86 | 8.76 + 0.30 = 9.06 | 0.9× | 808 MiB | all 0 | 9.57, 9.60, 10.06, 10.04, 10.86 |

## Ablation impact on cold C0 (turbo-lean arm)

Baseline: `turbo_cold` median **11.39 s** (N=5). Disabling a feature raises wall time by the delta below; ≈0 within noise means the feature's effect on this cold scenario is below run-to-run variance.

| feature disabled | toggle | N | median wall (s) | Δ vs baseline |
| --- | --- | --- | ---: | ---: |
| PR #940 batched CAS commit | `TURBO_LEAN_BATCH_CAS_COMMIT=0` | N=3 | 11.52 | +0.13 (+1.1%) |
| PR #938 zygote | `TURBO_LEAN_BUILD_ZYGOTE=0` | N=3 | 11.47 | +0.08 (+0.7%) |

## Interpretation notes (cross-tool cache invalidation and outliers)

- **Asymmetric cross-tool invalidation is the dominant warm-state effect.** After a turbo-lean build materializes its outputs, the next `lake build` recompiles **185 modules** (measured from lake's `Built` lines; ~7.7 s, light modules ≈ 0.5 CPU-s each) even with zero source changes. In the other direction, after a lake build the next turbo-lean build recompiles only **10 modules** (waiver trio + `runLinter` exe cone; ~2.5–2.8 s) and CAS-restores the other 195. This single asymmetry explains every large warm-state number below: it is cache-invalidation overhead of *switching tools*, not per-tool sluggishness.
- **Warm C5 alternation (A3)**: `lake_noop` t1 = 0.13 s (its predecessor was a lake build — 0 modules rebuilt); t2–t5 ≈ 7.7 s each (predecessor was a turbo build — 185 modules rebuilt). `turbo_noop` is stable at ≈ 2.74 s throughout. The **reconciled same-tool no-ops (A3rec)** are the clean measurement: lake **0.13 s** (0.09 CPU-s) vs turbo **2.55 s** (4.30 CPU-s) — lake's no-op is ~20× faster because it only re-checks traces, while turbo pays a fixed ~2.5 s pipeline (dag, CAS keys, 10-module recompiles, restore verification) even when nothing changed.
- **Incremental — foundational edit (Basic.lean)**: `lake_inc_basic` t1 = **1.03 s** rebuilt **1 module** (`Batteries.Data.List.Basic`, 968 ms) — the isolated cost of the edit itself. Because the A/B toggle changes only a theorem's proof body and theorem proofs are erased from `.olean` files, the rebuilt `.olean` is byte-identical, so Lake's content-traced dependents (434 other jobs) all stayed fresh. t2–t5 ≈ 7.8 s rebuilt **185 modules** each — every one of those trials was preceded by turbo runs, so their medians measure the cross-tool invalidation, not the edit. For turbo-lean the edit adds **zero** modules beyond its 10-module baseline (`modules_compiled: 10` in t2–t5): CAS content keys are proof-erasure-insensitive, so no downstream module recompiles.
- **Incremental — leaf edit (Lemmas.lean)**: all five lake trials rebuilt 185 modules (~7.7 s) because no trial had a pure-lake predecessor (the script interleaves turbo arms between lake arms; the untimed reconcile only runs after the phase). The turbo arm again shows the 10-module baseline (edit adds no downstream recompiles). Note `Batteries.Data.List.Lemmas` is itself a heavy module (Part B alone spends 77.8 M heartbeats on one of its declarations), so an edit to it is not in the same cost class as the Basic.lean t1 outlier.
- **Zygote ablation (PR #938) is wall-neutral but CPU-positive**: disabling the zygote leaves cold wall time nearly unchanged (+0.08 s, within noise) but raises median CPU by ≈ 15 s (111.75 s vs 96.76 s user+sys) — the zygote's pre-warmed import prefix eliminates redundant elaboration work across the 16-way schedule, which on a cold build (where everything compiles anyway) shows up as saved CPU rather than saved wall.
- **Batched CAS commit ablation (PR #940)**: +0.13 s (+1.1%) wall when disabled on a cold build — consistent with its design target (fewer, larger CAS commits matter on incremental/warm builds where commit count × fsync latency dominates, not on a first full build).

## Local vs independently audited (`--audit`, kernel replay)

`turbo-lean build` emits `audit_mode: fast_local` (`audited: false`) — compile + CAS, no independent kernel replay. `turbo-lean build --audit` emits `audit_mode: kernel_replay` (`audited: true`) — every module's kernel proof is independently replayed (KernelGate-verified axioms only), sliced by a memory budget (34.7 GiB budget / 17.4 GiB child cap on this VM).

| scenario | arm | mode | trials | median wall (s) | receipt |
| --- | --- | --- | --- | ---: | --- |
| Cold C0 (full 205-module) | `turbo-lean build` | fast_local | N=5 | 11.39 | `audited:false`, 205/205 compiled |
| Cold C0 (full 205-module) | `turbo-lean build --audit` | kernel_replay | 1 (untimed verification run) | 16.75 | `audited:true`, 205/205 compiled under kernel replay |
| Incremental (Basic.lean) (warm CAS) | `turbo-lean build --audit` | kernel_replay | N=5 | 5.86 | IQR 5.85–5.86 s, `audited:true` |
| Incremental (Lemmas.lean) (warm CAS) | `turbo-lean build --audit` | kernel_replay | N=5 | 5.71 | IQR 5.68–5.83 s, `audited:true` |
| Incremental (Basic.lean) (warm CAS) | `turbo-lean build` | fast_local | N=5 | 2.77 | IQR 2.75–2.78 s, `audited:false` |
| Incremental (Lemmas.lean) (warm CAS) | `turbo-lean build` | fast_local | N=5 | 2.75 | IQR 2.72–2.81 s, `audited:false` |

Note on the audited incremental arms: each `--audit` trial runs immediately after the corresponding local trial and therefore reuses its fresh outputs (`modules_compiled` ≈ 10 vs 19), so the wall time is dominated by the independent kernel replay of the 174 CAS-cached modules — the honest cost of an audit-grade pass on a warm tree.

### Part B per-trial detail

| trial | exit | wall (s) | shard verdict |
| --- | --- | ---: | --- |
| 1 | 0 | 9.57 | theorem_verified |
| 2 | 0 | 9.60 | theorem_verified |
| 3 | 0 | 10.06 | theorem_verified |
| 4 | 0 | 10.04 | theorem_verified |
| 5 | 0 | 10.86 | theorem_verified |

**Part B result: 5/5 PASS** (exit 0, shard kernel-verified) — median wall 10.04 s, IQR 9.60–10.06 s, min–max 9.57–10.86 s.

## fsync/fdatasync accounting (Goal §5)

Cold C0 `turbo-lean build` (fresh CAS, clean tree) under `strace -f -c -e trace=fsync,fdatasync`: **total 6403 fsync+fdatasync calls** (`fsync` = 6403).
Goal §5 target < 100: **NOT MET**.

*(strace inflates wall time ~several-fold; the count, not the wall time, is the measurement. Raw strace table:)*

```
% time     seconds  usecs/call     calls    errors syscall
------ ----------- ----------- --------- --------- ----------------
100.00    1.102726         172      6403           fsync
------ ----------- ----------- --------- --------- ----------------
100.00    1.102726         172      6403           total
strace-run-rc=0 (wall time inflated by strace; count is the goal)
```

## Phase breakdown (`TURBO_LEAN_PROFILE_PHASES=1`, cold C0 turbo-lean build)

```
[turbo-lean][profile] after_dag: cfg=0ms dag=9ms dag_nodes=205
[turbo-lean][profile] after_ext: ext_digests=0ms unique_ext=0 ext_replay=0ms(n=0, overlapped=false)
[turbo-lean][profile] after_blevels: elapsed=19ms
[turbo-lean][profile] compile_dispatch: Batteries.Data.List.Basic (elapsed=75ms)
[turbo-lean][profile] compile_dispatch: Batteries.CodeAction.Deprecated (elapsed=75ms)
[turbo-lean][profile] compile_dispatch: Batteries.Control.ForInStep.Basic (elapsed=75ms)
[turbo-lean][profile] compile_dispatch: Batteries.Tactic.Init (elapsed=76ms)
[turbo-lean][profile] compile_dispatch: Batteries.Tactic.SeqFocus (elapsed=76ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.String.Legacy (elapsed=76ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.Nat.Basic (elapsed=76ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.AssocList.Basic (elapsed=77ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.String.Basic (elapsed=77ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.BinaryHeap.Basic (elapsed=77ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.Float.Lemmas.Basic (elapsed=77ms)
[turbo-lean][profile] compile_dispatch: Batteries.Control.Lemmas (elapsed=77ms)
[turbo-lean][profile] compile_dispatch: Batteries.CodeAction.Attr (elapsed=77ms)
[turbo-lean][profile] compile_dispatch: Batteries.Lean.Position (elapsed=78ms)
[turbo-lean][profile] compile_dispatch: Batteries.Util.Panic (elapsed=78ms)
[turbo-lean][profile] compile_dispatch: Batteries.Lean.Expr (elapsed=78ms)
[turbo-lean][profile] compile_dispatch: Batteries.Control.ForInStep.Lemmas (elapsed=211ms)
[turbo-lean][profile] compile_dispatch: Batteries.Util.LibraryNote (elapsed=222ms)
[turbo-lean][profile] compile_dispatch: Batteries.Control.AlternativeMonad (elapsed=236ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.Float.Bits (elapsed=243ms)
[turbo-lean][profile] compile_dispatch: Batteries.Util.Incremental (elapsed=250ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.Nat.Lemmas (elapsed=299ms)
[turbo-lean][profile] compile_dispatch: Batteries.Tactic.GeneralizeProofs (elapsed=317ms)
[turbo-lean][profile] compile_dispatch: Batteries.Lean.TagAttribute (elapsed=349ms)
[turbo-lean][profile] compile_dispatch: Batteries.Util.Eval (elapsed=378ms)
[turbo-lean][profile] compile_dispatch: Batteries.CodeAction.Misc (elapsed=398ms)
[turbo-lean][profile] compile_dispatch: Batteries.Tactic.Alias (elapsed=464ms)
[turbo-lean][profile] compile_dispatch: Batteries.Classes.Order (elapsed=500ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.Nat.Digits (elapsed=512ms)
[turbo-lean][profile] compile_dispatch: Batteries.Tactic.Trans (elapsed=533ms)
[turbo-lean][profile] compile_dispatch: Batteries.Lean.AttributeExtra (elapsed=547ms)
[turbo-lean][profile] compile_dispatch: Batteries.Tactic.HelpCmd (elapsed=570ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.MLList.Basic (elapsed=628ms)
[turbo-lean][profile] compile_dispatch: Batteries.Tactic.Unreachable (elapsed=651ms)
[turbo-lean][profile] compile_dispatch: Batteries.Tactic.DoCommand (elapsed=658ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.Array.QSort (elapsed=661ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.Fin.Basic (elapsed=708ms)
[turbo-lean][profile] compile_dispatch: Batteries.Linter.UnnecessarySeqFocus (elapsed=792ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.UInt (elapsed=920ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.Char.Basic (elapsed=929ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.Float.Lemmas.Arithmetic (elapsed=952ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.BinomialHeap.Basic (elapsed=1107ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.BinaryHeap.WF (elapsed=1179ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.PairingHeap (elapsed=1283ms)
[turbo-lean][profile] compile_dispatch: Batteries.Linter.UnreachableTactic (elapsed=1315ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.Vector.Basic (elapsed=1411ms)
[turbo-lean][profile] compile_dispatch: Batteries.Control.LawfulMonadState (elapsed=1454ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.Float.Scale (elapsed=1472ms)
[turbo-lean][profile] compile_dispatch: Batteries.Linter.Basic (elapsed=1510ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.Array.Basic (elapsed=1547ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.Fin.Lemmas (elapsed=1573ms)
[turbo-lean][profile] compile_dispatch: Batteries.Tactic.Case (elapsed=1664ms)
[turbo-lean][profile] compile_dispatch: Batteries.Lean.Meta.Basic (elapsed=1685ms)
[turbo-lean][profile] compile_dispatch: Batteries.Tactic.SqueezeScope (elapsed=1697ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.Char.AsciiCasing (elapsed=1741ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.List.Interleave (elapsed=1760ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.Float.Lemmas.Order (elapsed=1785ms)
[turbo-lean][profile] compile_dispatch: Batteries.Lean.EStateM (elapsed=2003ms)
[turbo-lean][profile] compile_dispatch: Batteries.Util.Cache (elapsed=2150ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.Fin.Fold (elapsed=2190ms)
[turbo-lean][profile] compile_dispatch: Batteries.Linter.Misc (elapsed=2198ms)
[turbo-lean][profile] compile_dispatch: Batteries.Linter.Frontend (elapsed=2201ms)
[turbo-lean][profile] compile_dispatch: Batteries.Linter.Simp (elapsed=2458ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.List.Lemmas (elapsed=2536ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.AssocList.Lemmas (elapsed=2540ms)
[turbo-lean][profile] compile_dispatch: Batteries.CodeAction.Match (elapsed=2573ms)
[turbo-lean][profile] compile_dispatch: Batteries.Linter.TypeClass (elapsed=2590ms)
[turbo-lean][profile] compile_dispatch: Batteries.Tactic.OpenPrivate (elapsed=2626ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.Int (elapsed=2698ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.Float.Basic (elapsed=2760ms)
[turbo-lean][profile] compile_dispatch: Batteries.Util.ProofWanted (elapsed=2805ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.String.Lemmas (elapsed=2909ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.UnionFind.Basic (elapsed=2982ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.Fin.Coding (elapsed=3030ms)
[turbo-lean][profile] compile_dispatch: Batteries.Control.Nondet.Basic (elapsed=3032ms)
[turbo-lean][profile] compile_dispatch: Batteries.Logic.Equiv (elapsed=3038ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.Float.ErrorFree (elapsed=3095ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.Array.Merge (elapsed=3176ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.Random.MersenneTwister (elapsed=3180ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.AssocList (elapsed=3186ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.BitVec.Basic (elapsed=3282ms)
[turbo-lean][profile] compile_dispatch: Batteries.Lean.Util.EnvSearch (elapsed=3316ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.OrderedAssocList (elapsed=4400ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.Fin.OfBits (elapsed=4402ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.DList.Basic (elapsed=4405ms)
[turbo-lean][profile] compile_dispatch: Batteries.Tactic.PrintDependents (elapsed=4407ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.List.Pairwise (elapsed=4412ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.ByteArray (elapsed=4415ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.Stream (elapsed=4420ms)
[turbo-lean][profile] compile_dispatch: Batteries.Linter (elapsed=4427ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.Nat.Bisect (elapsed=4429ms)
[turbo-lean][profile] compile_dispatch: Batteries.Tactic.PrintPrefix (elapsed=4432ms)
[turbo-lean][profile] compile_dispatch: Batteries.Logic (elapsed=4438ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.UnionFind.Lemmas (elapsed=4442ms)
[turbo-lean][profile] compile_dispatch: Batteries.Lean.PersistentHashMap (elapsed=4446ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.List.Scan (elapsed=4454ms)
[turbo-lean][profile] compile_dispatch: Batteries.Tactic.Congr (elapsed=4510ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.BitVec.Lemmas (elapsed=4577ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.Float.Elementary (elapsed=4627ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.Nat.Bitwise.Lemmas (elapsed=4664ms)
[turbo-lean][profile] compile_dispatch: runLinter (elapsed=4703ms)
[turbo-lean][profile] compile_dispatch: Batteries.Lean.Meta.UnusedNames (elapsed=4725ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.String.AsciiCasing (elapsed=4744ms)
[turbo-lean][profile] compile_dispatch: Batteries.Tactic.PrintOpaques (elapsed=4776ms)
[turbo-lean][profile] compile_dispatch: Batteries.CodeAction.Basic (elapsed=4795ms)
[turbo-lean][profile] compile_dispatch: Batteries.Tactic.ShowUnused (elapsed=4805ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.Except (elapsed=4871ms)
[turbo-lean][profile] compile_dispatch: Batteries.Lean.LawfulMonadLift (elapsed=4878ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.Array.Pairwise (elapsed=4895ms)
[turbo-lean][profile] compile_dispatch: Batteries.Tactic.PermuteGoals (elapsed=4932ms)
[turbo-lean][profile] compile_dispatch: Batteries.Lean.HashMap (elapsed=4975ms)
[turbo-lean][profile] compile_dispatch: Batteries.Tactic.Instances (elapsed=4990ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.RunningStats (elapsed=5007ms)
[turbo-lean][profile] compile_dispatch: Batteries.Lean.NameMapAttribute (elapsed=5022ms)
[turbo-lean][profile] compile_dispatch: Batteries.Lean.Meta.Expr (elapsed=5030ms)
[turbo-lean][profile] compile_dispatch: Batteries.Lean.Meta.Simp (elapsed=5043ms)
[turbo-lean][profile] compile_dispatch: Batteries.Util.ExtendedBinder (elapsed=5065ms)
[turbo-lean][profile] compile_dispatch: Batteries.Lean.Meta.Inaccessible (elapsed=5101ms)
[turbo-lean][profile] compile_dispatch: Batteries.Lean.Meta.InstantiateMVars (elapsed=5173ms)
[turbo-lean][profile] compile_dispatch: Batteries.Lean.PersistentHashSet (elapsed=5175ms)
[turbo-lean][profile] compile_dispatch: Batteries.Lean.MonadBacktrack (elapsed=5199ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.DList.Lemmas (elapsed=5209ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.ByteSlice (elapsed=5250ms)
[turbo-lean][profile] compile_dispatch: Batteries.Tactic.Lemma (elapsed=5270ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.List.ArrayMap (elapsed=5279ms)
[turbo-lean][profile] compile_dispatch: Batteries.Lean.Meta.DiscrTree (elapsed=5296ms)
[turbo-lean][profile] compile_dispatch: Batteries.Tactic.NoMatch (elapsed=5312ms)
[turbo-lean][profile] compile_dispatch: Batteries.Util.Pickle (elapsed=5322ms)
[turbo-lean][profile] compile_dispatch: Batteries.Lean.LawfulMonad (elapsed=5333ms)
[turbo-lean][profile] compile_dispatch: Batteries.Lean.Meta.SavedState (elapsed=5345ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.MLList.Heartbeats (elapsed=5361ms)
[turbo-lean][profile] compile_dispatch: Batteries.Control.OptionT (elapsed=5363ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.Float.Rat (elapsed=5418ms)
[turbo-lean][profile] compile_dispatch: Batteries.Lean.IO.Process (elapsed=5424ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.BinomialHeap.Lemmas (elapsed=5431ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.FloatArray (elapsed=5455ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.Bool (elapsed=5470ms)
[turbo-lean][profile] compile_dispatch: Batteries.Classes.RatCast (elapsed=5480ms)
[turbo-lean][profile] compile_dispatch: Batteries.Lean.System.IO (elapsed=5483ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.List.Init.Lemmas (elapsed=5513ms)
[turbo-lean][profile] compile_dispatch: Batteries.Lean.HashSet (elapsed=5514ms)
[turbo-lean][profile] compile_dispatch: Batteries.Classes.Cast (elapsed=5533ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.Array.Init.Lemmas (elapsed=5537ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.List.Matcher (elapsed=5545ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.MLList.IO (elapsed=5556ms)
[turbo-lean][profile] compile_dispatch: Batteries.Tactic.Exact (elapsed=5558ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.Array.Match (elapsed=5560ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.List.Monadic (elapsed=5564ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.NameSet (elapsed=5567ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.Float.Lemmas (elapsed=5878ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.HashMap.Basic (elapsed=5879ms)
[turbo-lean][profile] compile_dispatch: Batteries.Lean.Json (elapsed=5880ms)
[turbo-lean][profile] compile_dispatch: Batteries.Lean.Syntax (elapsed=5882ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.Array.Monadic (elapsed=5885ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.String.Matcher (elapsed=5887ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.RBMap.Alter (elapsed=5889ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.RBMap.Basic (elapsed=5890ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.RBMap.Depth (elapsed=5892ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.RBMap.Lemmas (elapsed=5895ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.RBMap.WF (elapsed=5896ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.Array.Lemmas (elapsed=5910ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.List.Perm (elapsed=5912ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.List.Count (elapsed=5914ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.Range.Lemmas (elapsed=5915ms)
[turbo-lean][profile] compile_dispatch: Batteries.Tactic.Basic (elapsed=5936ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.Rat.Float (elapsed=5938ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.Vector.Monadic (elapsed=5939ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.Nat.Bitwise (elapsed=5950ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.String (elapsed=5955ms)
[turbo-lean][profile] compile_dispatch: Batteries.Lean.Except (elapsed=5956ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.RBMap (elapsed=5958ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.Range (elapsed=5960ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.Fin (elapsed=5965ms)
[turbo-lean][profile] compile_dispatch: Batteries.CodeAction (elapsed=5997ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.HashMap (elapsed=6006ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.Float (elapsed=6023ms)
[turbo-lean][profile] compile_dispatch: Batteries.Classes.SatisfiesM (elapsed=6037ms)
[turbo-lean][profile] compile_dispatch: Batteries.Lean.Float (elapsed=6048ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.Rat (elapsed=6055ms)
[turbo-lean][profile] compile_dispatch: Batteries.Lean.SatisfiesM (elapsed=6066ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.Nat (elapsed=6072ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.MLList (elapsed=6092ms)
[turbo-lean][profile] compile_dispatch: Batteries.Recycling.MonadSatisfying (elapsed=6093ms)
[turbo-lean][profile] compile_dispatch: Batteries.Recycling.RBTree (elapsed=6110ms)
[turbo-lean][profile] compile_dispatch: Batteries.Tactic.Lint.TypeClass (elapsed=6120ms)
[turbo-lean][profile] compile_dispatch: Batteries.Tactic.Lint.Frontend (elapsed=6121ms)
[turbo-lean][profile] compile_dispatch: Batteries.Tactic.Lint.Basic (elapsed=6138ms)
[turbo-lean][profile] compile_dispatch: Batteries.Tactic.Lint.Misc (elapsed=6157ms)
[turbo-lean][profile] compile_dispatch: Batteries.Tactic.Lint.Simp (elapsed=6172ms)
[turbo-lean][profile] compile_dispatch: Batteries.Control.ForInStep (elapsed=6186ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.BinomialHeap (elapsed=6229ms)
[turbo-lean][profile] compile_dispatch: Batteries.Tactic.Lint (elapsed=6235ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.UnionFind (elapsed=6239ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.Char (elapsed=6254ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.BitVec (elapsed=6256ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.DList (elapsed=6266ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.Random (elapsed=6278ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.Array.Scan (elapsed=6398ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.List (elapsed=6480ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.Vector.Lemmas (elapsed=6781ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.Array (elapsed=6781ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.BinaryHeap.Lemmas (elapsed=7169ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.Vector (elapsed=7169ms)
[turbo-lean][profile] compile_dispatch: Batteries.Data.BinaryHeap (elapsed=7926ms)
[turbo-lean][profile] compile_dispatch: Batteries (elapsed=8009ms)
[turbo-lean][profile] module_builder: cfg=0ms dag=9ms ext_digests=0ms ext_replay=0ms(n=0) scheduler=8141ms staged_paths=0ms total=8160ms (dag_nodes=205 unique_ext=205 compiled=205 cached=0)
[turbo-lean][profile] exe_link @batteries/runLinter:exe: key=8ms restore=0ms (Ok(false))
[turbo-lean][profile] lake_build: native=8195ms link_exe=2774ms env=0ms stage_publish=0ms seed_shards=0ms (outputs=0 shards=0 exes_restored=0)
```

Build summary: status=`built`, modules_compiled=205/205, elapsed_ms=11244, audit_mode=`fast_local`.

## Appendix — turbo-lean JSON build summaries (per-trial census)

| phase | arm | trial | status | compiled / cached / reused | elapsed_ms | audited |
| --- | --- | --- | --- | ---: | ---: | --- |
| A1 | turbo_cold | 1 | built | 205 / 0 / 0 | 11777 | False |
| A1 | turbo_cold | 2 | built | 205 / 0 / 0 | 11396 | False |
| A1 | turbo_cold | 3 | built | 205 / 0 / 0 | 11316 | False |
| A1 | turbo_cold | 4 | built | 205 / 0 / 0 | 11379 | False |
| A1 | turbo_cold | 5 | built | 205 / 0 / 0 | 11284 | False |
| A1ablbatch | turbo_cold | 1 | built | 205 / 0 / 0 | 11516 | False |
| A1ablbatch | turbo_cold | 2 | built | 205 / 0 / 0 | 11492 | False |
| A1ablbatch | turbo_cold | 3 | built | 205 / 0 / 0 | 11523 | False |
| A1ablzyg | turbo_cold | 1 | built | 205 / 0 / 0 | 11140 | False |
| A1ablzyg | turbo_cold | 2 | built | 205 / 0 / 0 | 11465 | False |
| A1ablzyg | turbo_cold | 3 | built | 205 / 0 / 0 | 11495 | False |
| A2 | turbo_c4 | 1 | built | 10 / 195 / 0 | 2851 | False |
| A2 | turbo_c4 | 2 | built | 10 / 195 / 0 | 2795 | False |
| A2 | turbo_c4 | 3 | built | 10 / 195 / 0 | 2788 | False |
| A2 | turbo_c4 | 4 | built | 10 / 195 / 0 | 2816 | False |
| A2 | turbo_c4 | 5 | built | 10 / 195 / 0 | 3178 | False |
| A2 | turbo_c4_seqrestore | 1 | built | 10 / 195 / 0 | 3019 | False |
| A2 | turbo_c4_seqrestore | 2 | built | 10 / 195 / 0 | 3006 | False |
| A2 | turbo_c4_seqrestore | 3 | built | 10 / 195 / 0 | 3005 | False |
| A2 | turbo_c4_seqrestore | 4 | built | 10 / 195 / 0 | 3084 | False |
| A2 | turbo_c4_seqrestore | 5 | built | 10 / 195 / 0 | 3003 | False |
| A3 | turbo_noop | 1 | built | 10 / 195 / 0 | 2734 | False |
| A3 | turbo_noop | 2 | built | 10 / 195 / 0 | 2751 | False |
| A3 | turbo_noop | 3 | built | 10 / 195 / 0 | 2756 | False |
| A3 | turbo_noop | 4 | built | 10 / 195 / 0 | 2695 | False |
| A3 | turbo_noop | 5 | built | 10 / 195 / 0 | 2706 | False |
| A3rec | turbo_noop_reconciled | 1 | built | 10 / 195 / 0 | 2490 | False |
| A3rec | turbo_noop_reconciled | 2 | built | 10 / 195 / 0 | 2541 | False |
| A3rec | turbo_noop_reconciled | 3 | built | 10 / 195 / 0 | 2556 | False |
| A4 | turbo_audit_basic | 1 | built | 10 / 174 / 21 | 9607 | True |
| A4 | turbo_audit_basic | 2 | built | 10 / 195 / 0 | 5844 | True |
| A4 | turbo_audit_basic | 3 | built | 10 / 195 / 0 | 5849 | True |
| A4 | turbo_audit_basic | 4 | built | 10 / 195 / 0 | 5824 | True |
| A4 | turbo_audit_basic | 5 | built | 10 / 195 / 0 | 5833 | True |
| A4 | turbo_audit_lemmas | 1 | built | 16 / 184 / 5 | 9506 | True |
| A4 | turbo_audit_lemmas | 2 | built | 10 / 195 / 0 | 5648 | True |
| A4 | turbo_audit_lemmas | 3 | built | 10 / 195 / 0 | 5674 | True |
| A4 | turbo_audit_lemmas | 4 | built | 10 / 195 / 0 | 5695 | True |
| A4 | turbo_audit_lemmas | 5 | built | 10 / 195 / 0 | 5817 | True |
| A4 | turbo_inc_basic | 1 | built | 19 / 174 / 12 | 3288 | False |
| A4 | turbo_inc_basic | 2 | built | 10 / 195 / 0 | 2756 | False |
| A4 | turbo_inc_basic | 3 | built | 10 / 195 / 0 | 2746 | False |
| A4 | turbo_inc_basic | 4 | built | 10 / 195 / 0 | 2768 | False |
| A4 | turbo_inc_basic | 5 | built | 10 / 195 / 0 | 2713 | False |
| A4 | turbo_inc_lemmas | 1 | built | 17 / 184 / 4 | 4679 | False |
| A4 | turbo_inc_lemmas | 2 | built | 10 / 195 / 0 | 2738 | False |
| A4 | turbo_inc_lemmas | 3 | built | 10 / 195 / 0 | 2715 | False |
| A4 | turbo_inc_lemmas | 4 | built | 10 / 195 / 0 | 2709 | False |
| A4 | turbo_inc_lemmas | 5 | built | 10 / 195 / 0 | 2804 | False |

---

*End of report. Receipt file: `/tmp/final_acceptance_report.md`. Raw per-trial evidence: `/tmp/bench/results/*.time` + `*.log` (GNU time 1.9 `-v` per trial), `master_run.log`/`master_resume.log` (run ledgers), `hardware_env.txt`. VM is ready for destruction.*
