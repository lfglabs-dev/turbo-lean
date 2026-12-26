Complete verbatim contents of `/tmp/step4_acceptance_report.md`:

````markdown
# Step 4 — Whole-Package Acceptance Benchmark + W2-SLEAN-CANARY Report

**Machine:** leanci xlarge — 16 vCPU / 62 GiB RAM / 132 GiB free disk, Ubuntu 26.04 userland, kernel 7.3.7-NixOS. No root (child-cgroup `memory.max` not delegable; noted where relevant).
**Date:** 2026-12-25

## Pinned versions

| Artifact | Pin |
|---|---|
| `lfglabs-dev/turbo-lean` | commit `2ec440748eca017bab4ad382d3659949a587c0b8` (2026-12-25, "feat(build): exact-header quiescent CoW build parents with sub-ms parallel fork (W2-BUILD-ZYGOTE) (#938)"), built `cargo build --release --locked --bin turbo-lean`, binary sha256 `cb6b7f0b31be3136140a24e0bfdec4714b1546f85d99586e9dc5458391b14a7e` (`turbo-lean 0.1.0 (2ec44074)`) |
| Lean toolchain (Parts A/B) | `leanprover/lean4:v4.37.1` via elan (private ELAN_HOME; system `/opt/elan` read-only), Lake 5.0.0-src+6be762c |
| `leanprover-community/batteries` | tag `v4.37.0` = commit `18769424d1fbdc9c879be31a1c59d2f3aa5622b1` (repo-internal pin `leanprover/lean4:v4.37.0`; v4.37.1 toolchain used for A/B — clean compile, 0 errors) |
| Wrapper package | `wrapper` requires Batteries from git `@v4.37.0`; `Wrapper.lean = import Batteries`; default target builds all **205 modules** (`Wrapper` + 204 Batteries oleans; 206 incl. both roots) |
| slean (Part C) | `vjeux/slean:v4.37.0-slean.1.16.0`, git rev `8b77822a9339c36c9e3fc66123815b36aa075524`, Apache-2.0, multi-call binary sha256 `51230afe602a3c8c887a6a0007d766b96065c1825ce064406007212ab6eaa563`. **Max supported toolchain = v4.37.0 (no v4.37.1) → canary labeled MATCHED-4.37.0** (batteries' own pin), while A/B used stock v4.37.1. |

**Method notes.** N=5 interleaved trials (arms rotate within each trial index). Cold C0 = fresh copy of pristine template (sources + `.lake/packages` checkout, **no build artifacts**) + fresh turbo CAS (`--cache-dir`) or fresh `LAKE_CACHE_DIR`. Warm C4 = clean `.lake` build dirs + warm CAS/cache, at one fixed project path (turbo's C-ABI cache-key gate is project-path sensitive — verified empirically). Warm C5 = no-op re-run. Timing: monotonic wall + `getrusage(RUSAGE_CHILDREN)` user/sys + 20 ms `/proc` RSS sampler (aggregate across all descendant processes). Lake 5.0 has no `-j`; parallelism = `LEAN_NUM_THREADS` (stock) / `TURBO_LEAN_JOBS` (turbo). All runs `--no-daemon --no-telemetry` (turbo). strace = `strace -f -c -e trace=fsync,fdatasync` samples.

---

## PART A1 — Whole-package cold build (N=5, median [min–max])

| Arm (j=16) | wall (s) | user CPU | sys CPU | eff. par ((u+s)/w) | peak Σ RSS |
|---|---|---|---|---|---|
| turbo-lean `2ec44074` default (ZYGOTE=1) | 11.76 [11.69–11.87] IQR 0.06 | 77.4 | 13.1 | 7.69 | 757 MB |
| turbo-lean ZYGOTE=0 | 11.88 [11.35–12.01] IQR 0.28 | 90.8 | 15.5 | 8.92 | 86 MB |
| stock `lake build` | **8.53** [8.32–8.64] IQR 0.11 | 85.3 | 12.7 | 11.50 | 742 MB |

| Arm (j=8) | wall (s) | user CPU | sys CPU | eff. par | peak Σ RSS |
|---|---|---|---|---|---|
| turbo default (ZYGOTE=1) | 12.36 [11.93–12.49] | 76.8 | 12.6 | 7.25 | 954 MB |
| turbo ZYGOTE=0 | 12.48 [12.23–12.64] | 89.7 | 15.1 | 8.40 | 73 MB |
| stock lake | 9.00 [8.80–9.31] | 83.7 | 12.5 | 10.65 | 730 MB |

* All 30 trials: exit 0, exactly 206 `.olean`s, 0 errors.
* **W2-BUILD-ZYGOTE exact A/B:** zygote stats `hits=56 fallbacks=0 parents_killed=4` every cold run (56/56 modules forked CoW). Wall parity at C0 (11.76 vs 11.88 s; −1%), but **user+sys CPU −16%** (90.5s → 76.8s+12.6s? precisely 106.3→89.4 CPU-s) — the CoW parents eliminate per-module Lean startup re-initialization. Wall-neutral here because C0 is dominated by CAS ingest + I/O, not process startup.
* **Honest finding:** at this commit, stock lake is **1.4× faster on whole-package C0** (8.53 vs 11.76 s at j=16) — turbo's cold path pays content hashing/CAS ingest that lake skips; the value shows in warm/incremental (below).

## PART A2 — Warm cache (N=5, medians)

| Scenario | turbo-lean (warm CAS) | stock lake (warm cache) | speedup |
|---|---|---|---|
| C4 restore (clean build dir) | **6.99 s** [6.94–7.02] | 8.62 s [8.55–8.66] (= full rebuild; Lake's artifact cache stored **nothing** for a git dependency — verified empty) | 1.23× |
| C5 no-op (built tree) | 1.68 s [1.66–1.70] | **0.26 s** [0.26–0.27] | 0.15× (lake wins) |

turbo C4 restored all 206 oleans without recompilation (eff. par 1.03 = single-threaded restore/trace-revalidation). Lake C5 wins on pure trace no-op (0.26 s vs 1.68 s CAS+gate revalidation).

## PART A3 — Incremental edits (N=5, medians; setup build unmeasured)

Edit = append `\n` (content-hash invalidation). Foundational = `Batteries/Data/List/Basic.lean` (**20-module** transitive dependent cone); leaf = `Batteries/Data/List/Lemmas.lean` (10-module cone).

| Scenario | turbo-lean (warm CAS) | turbo `--audit` | stock lake | turbo vs lake |
|---|---|---|---|---|
| Foundational edit | 8.29 s [8.03–10.47] | 9.39 s [9.33–11.19] | **1.26 s** [1.16–1.27] | 0.15× |
| Leaf edit | 8.21 s [8.01–8.31] | 9.51 s [8.96–9.62] | **1.97 s** [1.97–1.97] | 0.24× |

All builds exit 0 with 206 oleans. `--audit` adds full kernel replay (+~1.1–1.3 s over local). **Finding:** for single-file incremental edits, stock lake's trace-based rebuild beats turbo's CAS path at this commit (turbo revalidates the whole action/graph + CAS round-trips ≈ 8 s floor).

`turbo-lean check Batteries/Data/List/Lemmas.lean --decl List.swap_swap_flip`:
* On a fresh tree (only `turbo build` prior): **FAILS 5/5** — `Unknown constant` errors for 3 same-file constants defined later in the file (`rel_of_isChain_cons_cons`, `isChain_of_isChain_cons`, `IsChain.cons_of_imp` at lines 484–511, "used" at 169–178) — a decl-shard elaboration bug/limitation at `2ec44074` on this file.
* After a whole-file check primes the shard cache: **PASS** — `SHARD CACHE HIT List.swap_swap_flip (coalesced=false, 1917 ms)`, exit 0.
* Whole-file `turbo-lean check Batteries/Data/List/Lemmas.lean`: **PASS**, `VERIFIED … via coalesced_shards (0 hits, 318 misses cached, 7671 ms)`.

## strace fsync samples (`-f -c -e trace=fsync,fdatasync`)

| Sample | exit | fsync | fdatasync | total |
|---|---|---|---|---|
| turbo cold C0 | 0 | 271 | 201 | **472** |
| turbo warm C4 | 0 | 11 | 0 | **11** |
| lake cold | 0 | 0 | 0 | **0** |
| lake warm C4 | 0 | 0 | 0 | **0** |

**W2-FSYNC-BATCH interpretation:** turbo-lean batches durability syncs to ~2.3 fsync-ish per module on cold (472 for 205 modules + traces), 11 on warm restore. Stock Lake 5.0 issues **zero** fsyncs (buffered writes only — faster, but no crash-durability guarantee; the fsyncs turbo makes are the deliberate durability feature, batched).

## PART B — Memory-constrained cold build, j=16, `TURBO_LEAN_MEM_BUDGET_MB=8192` (N=3)

`memory.max=8G` via cgroup was **unavailable** (kernel does not delegate the memory controller into this sandbox's child cgroups — only `cgroup.procs` materializes; `memory.peak` absent). The active limiter was turbo's own budget env; OOM monitored via exit codes, output scan, and the RSS sampler.

| Arm | wall (s) median | peak Σ RSS (MB) | OOM count | exit 0 |
|---|---|---|---|---|
| `TURBO_LEAN_RSS_SCHED=1` | 12.90 [12.48–28.96]* | 472 / 673 / 339 | **0** | 3/3 |
| `TURBO_LEAN_RSS_SCHED=0` | 12.91 [12.57–13.70] | 332 / 757 / 1370 | **0** | 3/3 |

\* `rss1_t1` = 28.96 s one-off (fresh-CAS proof-worker compile inside the trial; later trials reuse the /dev/shm worker). Excluding t1: rss1 12.48–12.90 vs rss0 12.57–12.91 — **parity**. Peak RSS never approached 8 GiB (≤1.4 GiB), zero OOM kills, zero errors in all 6 trials. **W2-RSS: PASS (no regressions, no OOM).**

---

## PART C — W2-SLEAN-CANARY (slean v4.37.0-slean.1.16.0, matched-4.37.0)

`SLEAN_PACK=0` verified: slean writes **stock** `.olean/.olean.private/.olean.server/.ir/.ir.sig/.ilean/.c` + stock Lake `.trace/.hash` files (Small.c, Small.trace, Small.olean observed on disk), exactly per DIFFERENCES.md.

### C.1 Small 5-decl file (`Small.lean`: 1 def + 3 theorems + 1 simp example)

| Step | Tool | Result | Wall |
|---|---|---|---|
| Elaborate (`SLEAN_PACK=0`) | slean lake | **PASS** (exit 0, stock-layout artifacts) | 0.46 s |
| Import replay (`import Small`, `#check` + `#print axioms`) | stock lean v4.37.0 | **PASS** — statements exact, `does not depend on any axioms` | 0.09 s |
| Kernel replay | stock leanchecker v4.37.0 | **PASS** (exit 0) | 0.20 s |
| KernelGate | turbo-lean `seed-oleans` (fresh CAS) | **PASS** (exit 0, `modules_up_to_date_reused=1`) | 0.16 s |
| turbo-lean zygote worker under slean toolchain | turbo `leanc` | **FAIL** — `leanc -O3 -c TurboLean_Blake3.c` fails in cleared env (turbo's worker build is not slean-leanc compatible) | — |

### C.2 `Batteries/Data/List/Lemmas.lean` import cone

| Step | slean | stock v4.37.0 |
|---|---|---|
| Build cone | **PASS** 4.76 s | PASS 3.01 s |

### C.3 Full Batteries (205 modules)

| Step | slean-built tree | stock-built tree | Comparison |
|---|---|---|---|
| Build (`lake build`, `SLEAN_PACK=0`) | **PASS** 6.35 s (205 oleans) | PASS 7.22 s (206 oleans) | — |
| Stock lean import replay (`import Batteries` + 3×`#check` + 2×`#print axioms`) | **PASS** 0.19 s | PASS 0.19 s | **outputs byte-identical** (statements + axiom sets) |
| leanchecker full transitive kernel replay | **PASS** 32.53 s | PASS 12.67 s | outputs identical; slean oleans re-check **2.6× slower** in stock leanchecker (layout/proof-terms cost, still fully correct) |
| turbo-lean KernelGate (`build --audit`: full independent `Kernel.Environment.replay` + KernelGate) | **PASS** 2.57 s, exit 0 | — | accepted slean-produced oleans |
| turbo-lean `audit-axioms Batteries` | **ok=True**, 0 offenders, axioms ⊆ {propext, Classical.choice, Quot.sound} | identical result | **outputs identical** |

### C.4 Elaboration CPU profile (Goal §9; `set_option profiler true`, threshold 0; probe = typeclass + simp + grind + kernel bignum `decide`)

| Phase (cumulative) | slean | stock v4.37.0 |
|---|---|---|
| parsing | 2.76 ms | 1.52 ms |
| elaboration | 9.59 ms | 7.13 ms |
| typeclass inference | **6.14 ms** | 15.4 ms |
| simp | 11.6 ms | 11.1 ms |
| grind (incl. ematch/simp/ring) | 6.46 ms | 6.68 ms |
| tactic execution | 30.1 ms | 22.4 ms |
| kernel type checking | 20.9 ms | 15.2 ms |
| LCNF+IR compilation | 1.99 ms | 2.38 ms |
| **whole-file wall** | **1.161 s** | **0.263 s** |

The 4.4× whole-file gap is **first-import of foreign (stock-built) oleans**: slean re-verifies each imported module once (its README documents this exact first-import cost; subsequent imports are ~2.5 s class). Elab-phase CPU is at parity (typeclass inference actually 2.5× faster in slean). No `perf` available (no root); breakdown is from Lean's built-in cumulative profiler, identical option set both sides.

### C.5 GO / KILL

**GO (conditional).** Compatibility is clean end-to-end at matched v4.37.0: every stock consumer (lean import, leanchecker, turbo-lean KernelGate/audit-axioms) accepts `SLEAN_PACK=0` output with byte-identical statements and axiom sets across small file, Lemmas cone and all 205 modules; zero false proofs, zero offender axioms. slean full-build is on par with stock at this scale (6.35 vs 7.22 s). Conditions: (1) adopt only with `SLEAN_PACK=0` for toolchains/turbo-lean interop; (2) slean cannot host turbo-lean's own proof worker (`leanc` incompat) — turbo-lean must keep running stock lean for its kernel machinery; (3) leanchecker on slean oleans is 2.6× slower, so audit-heavy pipelines should keep stock-built oleans for re-checking; (4) pin to batteries' v4.37.0 (no v4.37.1 slean release yet).

---

## Bottom line

* Cold whole-package: stock lake 8.53 s < turbo 11.76 s (both j=16, 206/206 modules, 0 errors).
* W2-BUILD-ZYGOTE: zygote hits=56/fallbacks=0; wall-neutral at C0, **−16% CPU**; no regressions elsewhere.
* Warm C4: turbo 6.99 s vs lake 8.62 s (1.23×); C5 no-op: lake 0.26 s vs turbo 1.68 s.
* Incremental: lake 1.26–1.97 s vs turbo 8.2–8.3 s (lake wins at this commit); audited: 9.4–9.5 s.
* fsync: turbo batches to 472 cold / 11 warm; lake uses 0 (no durability syncs).
* W2-RSS @8 GiB budget: **0 OOMs**, peak ≤1.4 GiB, wall parity (RSS_SCHED on/off).
* W2-SLEAN-CANARY: **GO (conditional)** — full kernel-level compatibility with `SLEAN_PACK=0`; known gaps: slean-leanc × turbo worker, 2.6× leanchecker cost, v4.37.0-only.
* Tool bug found at `2ec44074`: `check --decl List.swap_swap_flip` fails on fresh trees in `Batteries/Data/List/Lemmas.lean` (shard elaboration); passes after whole-file check primes shards.

Raw per-trial data: `/tmp/step4_raw_results.json` (136 trials + strace + Part C + metadata; per-trial logs in `bench/logs/`).
````

That is the complete file (150 lines, 12,729 bytes, sha256 `f4170cf182966a3c86e37fb11527537f0f6401afd44881ee1257a471ad495bc2`). Safe to destroy the VM.