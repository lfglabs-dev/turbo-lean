//! `turbo-lean` CLI Entrypoint.
//!
//! Modular Architecture:
//! - [`check`]: Theorem-level & directory-level incremental verification (`turbo-lean check`)
//! - [`db`]: Machine-wide SQLite WAL coordinator, Singleflight, and hardlinked CAS (`state.db`)
//! - [`fast_check`]: Local multi-core CPU fast-check, Lean-kernel counterexample certification, and `agent-step` (`turbo-lean fast-check`)
//! - [`lake_build`]: Lake environment resolution, `/dev/shm` stat-summary cache, and `turbo-lean build`
//! - [`pack`]: `.tlpack` archive export/import, remote HTTP clients, and delta sync
//! - [`pr_verify`]: Git tree-aware PR classifier (`turbo-lean pr-verify`) and CI gate (`turbo-lean ci-verify`)
//! - [`receipt`]: BLAKE3 / HMAC-BLAKE3 / Ed25519 cryptographic verification receipts
//! - [`server`]: HTTP remote coordinator (`turbo-lean serve`) and endpoint handlers
//! - [`shm_cache`]: Unified `/dev/shm` atomic write, quota LRU, and debug logging helpers
//! - [`splitter`]: Stateful AST Command Splitter, Scope Tracker, and Axiom Hygiene Scanner
//! - [`zygote`]: Persistent Lean 4 Zygote daemon and Prefix-Tree `fork()` Copy-on-Write cache

mod authority_pack;
pub mod c_abi;
pub mod cache_sync;
mod check;
pub mod dag_scheduler;
mod db;
mod epoch_pack;
pub mod fast_check;
pub mod funnel;
pub mod kernel;
mod lake_build;
pub mod materialize_plan;
pub mod matryoshka;
pub mod mcp;
pub mod module_builder;
mod onboarding;
mod pack;
pub mod phase_timing;
mod pr_verify;
pub mod rbe;
pub mod receipt;
pub mod remote_prebuild;
pub mod server;
pub mod shm_cache;
mod splitter;
mod trusted_tools;
#[cfg(all(test, unix))]
mod worktree_test_support;
pub mod zygote;

pub use fast_check::*;
pub use lake_build::*;
pub use pr_verify::*;
pub use rbe::*;

/// Deterministic BLAKE3 digest of all Rust sources, Lean specs/workers, and compiled C-ABI inputs
/// baked at build time by `crates/turbo-lean/build.rs`.
pub const TURBO_LEAN_BUILD_EPOCH: &str = env!("TURBO_LEAN_BUILD_EPOCH");

/// Fixed-width 16-hex prefix of [`TURBO_LEAN_BUILD_EPOCH`] for compact `/dev/shm` and filename tags.
pub fn build_epoch_short() -> &'static str {
    &TURBO_LEAN_BUILD_EPOCH[..16]
}

use anyhow::{Context as _, Result};
use clap::{Parser, Subcommand};
#[cfg_attr(not(test), allow(unused_imports))]
use db::TurboStore;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

#[derive(Parser)]
#[command(
    name = "turbo-lean",
    version = env!("TURBO_LEAN_VERSION"),
    about = "High-performance, distributed build, verification, and counterexample tooling for Lean 4"
)]
pub(crate) struct Cli {
    /// Optional custom CAS & SQLite directory (defaults to $TURBO_LEAN_HOME or ~/.cache/turbo-lean)
    #[arg(long, global = true)]
    cache_dir: Option<PathBuf>,

    /// Run once without starting or using a persistent local daemon
    #[arg(long, global = true)]
    no_daemon: bool,

    /// Output JSON results for agent/CI consumption
    #[arg(long, global = true)]
    json: bool,

    /// Optional memory budget cap in MiB (sets TURBO_LEAN_MAX_MEMORY_MB for hardware-adaptive governor)
    #[arg(long, global = true)]
    max_memory_mb: Option<u64>,

    /// Disable all local and remote telemetry for this invocation
    #[arg(long, global = true, default_value_t = false)]
    no_telemetry: bool,

    /// Telemetry mode (`on`/`metrics` [default: local metrics, remote off unless opted in], `full`/`opt-in` [remote opt-in], `local` [local spool only], `off`)
    #[arg(long, global = true, value_name = "MODE")]
    telemetry: Option<String>,

    /// Preserve `.lake` inodes and permissions: disable automatic linking/copying and worktree-dedup
    #[arg(long, global = true, default_value_t = false)]
    no_auto_worktree_link: bool,

    /// Never rebuild upstream dependencies: fail fast naming the missing/stale upstream .olean (leaf workers; alias --frozen-cone; also TURBO_LEAN_NO_REBUILD_UPSTREAM=1)
    #[arg(
        long,
        global = true,
        visible_alias = "frozen-cone",
        default_value_t = false
    )]
    no_rebuild_upstream: bool,

    /// Allow `run_cmd`/`run_elab`/`run_meta` inside balanced syntax quotations (`macro ... => \`(...)`, e.g. `Mathlib.Tactic.Linter.MinImports`; also `[hygiene] allow_macro_cmd = true` or `TURBO_LEAN_ALLOW_MACRO_CMD=1`)
    #[arg(long, global = true, default_value_t = false)]
    allow_macro_cmd: bool,

    /// Admit project-owned `@[csimp]` replacements matching this case-sensitive glob (`*`
    /// wildcard, `?` literal) for this run; repeatable, one pattern per flag. Merged on top of
    /// the base policy (explicit `TURBO_LEAN_ALLOWED_CSIMP`, else `[csimp] allow` in
    /// `turbo-lean.toml`); never accepted for untrusted, `pr-verify`, or `ci-verify` runs.
    #[arg(long = "allow-csimp", value_name = "GLOB", global = true)]
    allow_csimp: Vec<String>,

    #[command(subcommand)]
    command: Commands,
}

#[derive(Subcommand)]
enum Commands {
    /// Manage this user's local coordinator and workers
    Daemon {
        #[command(subcommand)]
        command: DaemonCommands,
    },
    /// Incremental two-level CAS build with automatic multi-agent Singleflight coalescing
    Build {
        /// Optional Lake targets to build
        targets: Vec<String>,
        /// Project root directory
        #[arg(long, default_value = ".")]
        project_dir: PathBuf,
        /// Trust domain ('trusted' or 'untrusted:<id>')
        #[arg(long, default_value = "trusted")]
        trust_domain: String,
        /// Pin built artifacts in CAS (0=normal, 1=main_branch, 2=toolchain)
        #[arg(long, default_value_t = 0)]
        pin_level: i64,
        /// Seed TheoremProofCAS with all verified theorem shards after build completes
        #[arg(long, default_value_t = false)]
        seed_shards: bool,
        /// Run full independent kernel replay (`Kernel.Environment.replay`) and `KernelGate` audit
        /// on all built/restored `.olean`s and mint `trusted` CAS authority
        #[arg(long, default_value_t = false)]
        audit: bool,
        /// Exclude project-relative file/directory globs (e.g. `experiments/**`; repeatable)
        #[arg(long = "exclude")]
        exclude: Vec<String>,
        /// After a successful build, write the Lean messages of every module of the targets'
        /// cone (compiled, cached or reused alike) to this file as JSON lines: module, origin,
        /// severity, file, line, column, message
        #[arg(long)]
        diagnostics_out: Option<PathBuf>,
        /// Stateless remote elaboration pool endpoint (`http://...`, `https://...`, or
        /// `vsock://<cid>:<port>`; falls back to `TURBO_LEAN_RBE_URL`, with instant local fallback
        /// on `503`/timeout/error)
        #[arg(long, env = "TURBO_LEAN_RBE_URL")]
        remote: Option<String>,
        /// Link `lean_exe` targets natively with `leanc` + cached dependency-cone archives (zero `lake build`; also `TURBO_LEAN_NATIVE_LINK=1`)
        #[arg(long, default_value_t = false)]
        native_link: bool,
        /// Optional path to `lean-native` binary for hybrid native executable lowering (also `TURBO_LEAN_NATIVE_BIN`)
        #[arg(long)]
        lean_native: Option<PathBuf>,
        /// Optional trust-isolated `slean` toolchain directory or `lean` binary for `--olean` module compilation (`SLEAN_PACK=0 SLEAN_CDN=0`; isolated in `slean_untrusted` CAS unless `--audit` replays every `.olean` through stock Lean's kernel)
        #[arg(long, env = "TURBO_LEAN_SLEAN_BACKEND")]
        slean_backend: Option<PathBuf>,
        /// Relax exact kernel/toolchain/build-pin checks (records `pin_free: true`, `kernel_pinned: false`)
        #[arg(long, default_value_t = false)]
        pin_free: bool,
    },
    /// Hydrate `.turbo_verified_sources.json` content-addressed manifests from existing `.olean` + Lake `.trace` artifacts (mtime-immune after git checkout/rebase)
    HydrateTraces {
        /// Project root directory
        #[arg(long, default_value = ".")]
        project_dir: PathBuf,
    },
    /// Fast theorem-level or declaration-level check using PrefixEnv sharding & direct Lean env
    Check {
        /// Path to the .lean file to check
        file: PathBuf,
        /// Optional specific theorem/lemma declaration name to check in isolation
        #[arg(long)]
        decl: Option<String>,
        /// Project root directory
        #[arg(long, default_value = ".")]
        project_dir: PathBuf,
        /// Number of parallel worker threads for multi-shard verification (defaults to available parallelism or 4)
        #[arg(short, long)]
        jobs: Option<usize>,
        /// Verify uncached theorem shards concurrently across worker threads
        #[arg(long, default_value_t = false)]
        parallel_shards: bool,
        /// Offload uncached theorem shard verification to a remote `turbo-lean serve` HTTP endpoint (e.g. http://127.0.0.1:9400)
        #[arg(long)]
        remote_http: Option<String>,
        /// Wall-clock budget in seconds for the whole check, from its start, shared by its Lean
        /// requests (0 = the `[zygote] timeout_secs` / `TURBO_LEAN_TIMEOUT_MS` budget if set, else
        /// 90 s per Lean request and 15 min in total for the checking phase; the one-time import
        /// replay of a large dependency such as Mathlib is not counted)
        #[arg(long, default_value_t = 0)]
        timeout: u64,
        /// Kernel verification engine (`auto`, `standard`, `con-leche`, `both`, `alien`, or `both-alien`)
        #[arg(long)]
        kernel: Option<String>,
        /// Emit `.olean`, `.ilean`, `.hash`, and Lake `.trace` artifacts into `.lake/build` on 0-sorry module check
        #[arg(long, default_value_t = false)]
        emit_olean: bool,
        /// Zero-lock speculative check: read-only store, never writes; requires `--decl`.
        #[arg(long, default_value_t = false, conflicts_with = "emit_olean")]
        ephemeral: bool,
        /// Trusted-only interactive proof-sketching mode: permit `sorry`/`sorryAx` without polluting verified caches
        #[arg(long, default_value_t = false)]
        allow_sorry: bool,
        /// Verification mode (`trusted` or `untrusted`; `--untrusted` / `--mode untrusted` is incompatible with `--allow-sorry`)
        #[arg(long, default_value = "trusted")]
        mode: String,
        /// Run in untrusted mode (alias for `--mode untrusted`)
        #[arg(long, default_value_t = false)]
        untrusted: bool,
        /// Exclude project-relative file/directory globs (e.g. `experiments/**`; repeatable)
        #[arg(long = "exclude")]
        exclude: Vec<String>,
        /// Fail at once if the file's statements (interface) differ from `HEAD`, before any Lean
        /// run, instead of re-checking every dependent with Lake (for proof-only edits)
        #[arg(long, default_value_t = false)]
        disallow_statement_changes: bool,
        /// Relax exact kernel/toolchain/build-pin checks (records `pin_free: true`, `kernel_pinned: false`)
        #[arg(long, default_value_t = false)]
        pin_free: bool,
    },
    /// Read-only public-signature & dependent blast-radius analyzer (`turbo-lean impact <file>` or `turbo-lean impact --changed-from <git-rev>`)
    Impact {
        /// Path to the `.lean` file to inspect (omit when using `--changed-from`)
        file: Option<PathBuf>,
        /// Optional Lean project root directory (defaults to auto-detected project root)
        #[arg(long, visible_alias = "dir")]
        project_dir: Option<PathBuf>,
        /// Optional git baseline revision to diff public/meta signatures against (defaults to `HEAD` in git repos)
        #[arg(long, visible_alias = "base")]
        rev: Option<String>,
        /// Compute the exact union of affected modules across all `.lean` and Lake input files changed since `<git-rev>`
        #[arg(long)]
        changed_from: Option<String>,
        /// Refine dependent impact using the declaration-level constant-cone index (`DeclConeIndex`,
        /// respecting `Prop` proof irrelevance vs `def` body propagation)
        #[arg(long, default_value_t = false)]
        decl_cone: bool,
    },
    /// Run local multi-core CPU fast counterexample search with Lean-kernel witness certification
    FastCheck {
        /// Path to a `.lean` fast-check file or harness
        file: PathBuf,
        /// Optional declaration name (`auto` selects the first extractable theorem/lemma)
        #[arg(long, alias = "transpile-lean")]
        decl: Option<String>,
        /// Compute backend (`cpu` or `auto`)
        #[arg(long, default_value = "cpu")]
        backend: String,
        /// Lean project root; a relative `FILE` is resolved against it (like `check`)
        #[arg(long)]
        project_dir: Option<PathBuf>,
    },
    /// Fast read-only counterexample refuter (W1-FUNNEL0): kernel-certified `Falsified`,
    /// `NotFalsified`, or fail-closed `Unknown` within `--budget-ms`
    Falsify {
        /// Path to the `.lean` file containing the declaration
        file: PathBuf,
        /// Optional declaration name (`auto` selects the first extractable theorem/lemma)
        #[arg(long)]
        decl: Option<String>,
        /// Wall-clock budget in milliseconds for the refutation attempt (0 = unbounded)
        #[arg(long, default_value_t = 4000)]
        budget_ms: u64,
    },
    /// Show live machine-wide CAS, SQLite WAL, and Singleflight status
    Status,
    /// Run Cost-Aware GDSF garbage collection and prune stale/deleted worktrees
    Gc {
        /// Maximum reclaimable (unlinked) bytes to keep in CAS (e.g. 10737418240 for 10 GiB)
        #[arg(long, default_value_t = 10 * 1024 * 1024 * 1024)]
        max_reclaimable_bytes: u64,
        /// Prune worktrees not seen in more than N seconds (-1 to only prune deleted directories)
        #[arg(long, default_value_t = 7 * 86400)]
        prune_worktrees_older_than_secs: i64,
        /// Preserve pinned blobs (pin_level > 0)
        #[arg(long, default_value_t = true)]
        keep_pinned: bool,
        /// Optional Lean project root directory
        #[arg(long)]
        project_dir: Option<PathBuf>,
    },
    /// Export deduplicated zstd CAS bundle (.tlpack) for CI or cross-machine sync
    Export {
        /// Output .tlpack file path
        #[arg(short, long)]
        output: PathBuf,
        /// Export only architecture-independent portable artifacts (.olean, .ilean, .c, expr_shard)
        #[arg(long, default_value_t = true)]
        portable_only: bool,
        /// Optional Ed25519 private signing key (32-byte hex seed; falls back to TURBO_LEAN_PACK_SIGNING_KEY)
        #[arg(long)]
        signing_key: Option<String>,
        /// Optional target module or library whose transitive DAG cone should be exported
        #[arg(long)]
        cone: Option<String>,
        /// Optional Lean project directory used to resolve `--cone` (defaults to current working directory)
        #[arg(short = 'p', long)]
        project_dir: Option<PathBuf>,
        /// Optional base `.tlpack` archive or manifest JSON; export only actions/blobs absent from the base with a bound `BaseAttestation`
        #[arg(long)]
        delta_from: Option<PathBuf>,
        /// Write the pack even when it has 0 actions while the store holds `local_unaudited`
        /// (fast-local build) actions, which are never exported; by default this fails
        #[arg(long)]
        allow_empty: bool,
    },
    /// Import and BLAKE3-verify a .tlpack CAS bundle into local SQLite & CAS
    Import {
        /// Input .tlpack file path
        input: PathBuf,
        /// Requested trust domain ('trusted' or 'untrusted')
        #[arg(long)]
        trust_domain: Option<String>,
        /// Optional Ed25519 public key (32-byte hex) required to accept packs into 'trusted'
        #[arg(long)]
        trusted_pubkey: Option<String>,
        /// Explicitly allow unattested (unsigned) packs into 'trusted' when no public key is configured
        #[arg(long, default_value_t = false)]
        allow_unattested_trusted: bool,
        /// Optional expected SHA-256 hex digest of the .tlpack archive
        #[arg(long)]
        expected_sha256: Option<String>,
    },
    /// Bidirectional delta synchronization with another machine (via HTTP URL or SSH host:path)
    Sync {
        /// Remote endpoint (e.g., http://100.77.4.93:9400 or ssh://dgx-spark)
        remote: String,
        /// Push only missing local actions/blobs to the remote coordinator via POST /import-delta (skip pull)
        #[arg(long, default_value_t = false)]
        push: bool,
        /// Explicitly perform bidirectional pull + push delta synchronization
        #[arg(long, default_value_t = false)]
        bidirectional: bool,
        /// Requested trust domain for pulled artifacts ('trusted' or 'untrusted')
        #[arg(long)]
        trust_domain: Option<String>,
        /// Optional Ed25519 public key (32-byte hex) required to accept pulled packs into 'trusted'
        #[arg(long)]
        trusted_pubkey: Option<String>,
        /// Explicitly allow unattested (unsigned) pulled packs into 'trusted' when no public key is configured
        #[arg(long, default_value_t = false)]
        allow_unattested_trusted: bool,
        /// Optional expected SHA-256 hex digest of pulled .tlpack payload
        #[arg(long)]
        expected_sha256: Option<String>,
    },
    /// Run remote offload & CAS synchronization server (e.g., on DGX Spark)
    Serve {
        /// Listen address (host:port)
        #[arg(long, visible_alias = "bind", default_value = "127.0.0.1:9400")]
        listen: String,
        /// Enable CUDA GPU fast-check offload
        #[arg(long, default_value_t = false)]
        gpu_enable: bool,
        /// Shared API token required via `X-Turbo-Token` or `Authorization: Bearer` (falls back to TURBO_LEAN_API_TOKEN)
        #[arg(long)]
        api_token: Option<String>,
        /// Explicitly allow unauthenticated HTTP requests when bound strictly to loopback (127.0.0.1 / ::1)
        #[arg(long, default_value_t = false)]
        allow_unauthenticated_local: bool,
    },
    /// CI verification gate with Trusted vs Untrusted PR sandboxing, axiom hygiene, and kernel attestation
    CiVerify {
        /// Verification mode: 'trusted' or 'untrusted'
        #[arg(long, default_value = "trusted")]
        mode: String,
        /// Trusted git revision supplying allowlists (without --base, use restrictive defaults)
        #[arg(long)]
        base: Option<String>,
        /// Project root directory
        #[arg(long, default_value = ".")]
        project_dir: PathBuf,
        /// Optional path to write a cryptographic JSON verification receipt
        #[arg(long)]
        receipt: Option<PathBuf>,
        /// Optional Ed25519 signing key (32-byte hex seed; falls back to TURBO_LEAN_RECEIPT_SIGNING_KEY)
        #[arg(long)]
        signing_key: Option<String>,
        /// Seed TheoremProofCAS with all verified theorem shards after CI verification succeeds
        #[arg(long, default_value_t = false)]
        seed_shards: bool,
        /// Optional subdirectory or file scope to restrict verification to (e.g. ProximityPrize/SubmissionUpper)
        #[arg(long)]
        scope: Option<PathBuf>,
        /// Kernel verification engine (`auto`, `standard`, `con-leche`, `both`, `alien`, or `both-alien`)
        #[arg(long)]
        kernel: Option<String>,
        /// Exclude project-relative file/directory globs (e.g. `experiments/**`; repeatable)
        #[arg(long = "exclude")]
        exclude: Vec<String>,
        /// Relax exact kernel/toolchain/build-pin checks (records `pin_free: true`, `kernel_pinned: false`)
        #[arg(long, default_value_t = false)]
        pin_free: bool,
    },
    /// Seed TheoremProofCAS with theorem shards from verified/hygienic project modules in a single SQLite transaction
    SeedShards {
        /// Project root directory
        #[arg(long, default_value = ".")]
        project_dir: PathBuf,
        /// Trust domain ('trusted' or 'untrusted:<id>')
        #[arg(long, default_value = "trusted")]
        trust_domain: String,
        /// Require a pre-compiled .olean in .lake/build/lib/lean for each seeded module
        #[arg(long, default_value_t = false)]
        require_olean: bool,
        /// Exclude project-relative file/directory globs (e.g. `experiments/**`; repeatable)
        #[arg(long = "exclude")]
        exclude: Vec<String>,
    },
    /// Adopt up-to-date on-disk .olean artifacts into per-module CAS after batched kernel audit/replay
    SeedOleans {
        /// Project root directory
        #[arg(short = 'p', long, default_value = ".")]
        project_dir: PathBuf,
        /// Optional Lake library/module targets to scope seeding to (repeatable)
        #[arg(long = "target")]
        targets: Vec<String>,
        /// Maximum parallel module workers (0 = auto)
        #[arg(short = 'j', long, default_value_t = 0)]
        jobs: usize,
        /// Exclude project-relative file/directory globs (e.g. `experiments/**`; repeatable)
        #[arg(long = "exclude")]
        exclude: Vec<String>,
    },
    /// Verify a cryptographic CI verification receipt and detect any altered theorem statements in < 1 ms
    VerifyReceipt {
        /// Path to the verification receipt JSON file (positional)
        receipt: Option<PathBuf>,
        /// Path to the verification receipt JSON file (--receipt flag)
        #[arg(long = "receipt")]
        receipt_flag: Option<PathBuf>,
        /// Optional expected project-wide InterfaceHash (BLAKE3 hex)
        #[arg(long)]
        expected_interface_hash: Option<String>,
        /// Require an exact, independently supplied CI or pr-verify action key (does not authenticate the receipt)
        #[arg(long)]
        expected_action_key: Option<String>,
        /// Optional baseline receipt JSON file to diff per-file theorem interfaces against
        #[arg(long)]
        baseline_receipt: Option<PathBuf>,
        /// Optional Ed25519 public key (32-byte hex; falls back to TURBO_LEAN_RECEIPT_VERIFY_PUBKEY)
        #[arg(long)]
        verify_pubkey: Option<String>,
        /// Fail closed if the receipt does not carry a valid Ed25519 signature
        #[arg(long, default_value_t = false)]
        require_signature: bool,
    },
    /// Git-aware incremental PR verifier: diffs against `--base <git-ref>` and verifies only modified theorem proofs in isolation
    PrVerify {
        /// Project root directory
        #[arg(long, default_value = ".")]
        project_dir: PathBuf,
        /// Baseline git reference to compare against (e.g. HEAD, origin/main)
        #[arg(long, default_value = "HEAD")]
        base: String,
        /// Verification mode: 'trusted' or 'untrusted'
        #[arg(long, default_value = "trusted")]
        mode: String,
        /// Fail closed immediately if any theorem statement or definition signature changed relative to --base
        #[arg(long, default_value_t = false)]
        disallow_statement_changes: bool,
        /// Optional path to write a cryptographic JSON verification receipt
        #[arg(long)]
        receipt: Option<PathBuf>,
        /// Optional Ed25519 signing key (32-byte hex seed; falls back to TURBO_LEAN_RECEIPT_SIGNING_KEY)
        #[arg(long)]
        signing_key: Option<String>,
        /// Offload uncached theorem shard verification to a remote `turbo-lean serve` HTTP endpoint (e.g. http://127.0.0.1:9400)
        #[arg(long)]
        remote_http: Option<String>,
        /// Optional subdirectory or file scope to restrict verification to (e.g. ProximityPrize/SubmissionUpper)
        #[arg(long)]
        scope: Option<PathBuf>,
        /// Emit cone pruning statistics (`total_project_theorems`, `dirty_cone_theorems`, `pruned_percentage`, `estimated_lake_build_saved_ms`)
        #[arg(long, default_value_t = false)]
        cone_stats: bool,
        /// Cap the maximum number of cone verification jobs (`0` = uncapped)
        #[arg(long, default_value_t = 0)]
        max_cone_jobs: usize,
        /// Absolute external kernel checker path outside the checkout for dual-auditor cross-checking
        #[arg(long)]
        nanoda_bin: Option<PathBuf>,
        /// Kernel verification engine (`auto`, `standard`, `con-leche`, `both`, `alien`, or `both-alien`)
        #[arg(long)]
        kernel: Option<String>,
        /// Exclude project-relative file/directory globs (e.g. `experiments/**`; repeatable)
        #[arg(long = "exclude")]
        exclude: Vec<String>,
        /// Relax exact kernel/toolchain/build-pin checks (records `pin_free: true`, `kernel_pinned: false`)
        #[arg(long, default_value_t = false)]
        pin_free: bool,
    },
    /// Unified sub-millisecond to few-millisecond agent verification funnel:
    /// Stage 0 (hygiene & cone cache) -> Stage 1 (spec vacuity & certified fast-check with hypothesis suggestion) -> Stage 2 (Zygote kernel verification)
    #[command(visible_alias = "prove-step")]
    AgentStep {
        /// Path to the .lean file
        file: PathBuf,
        /// Optional declaration name to verify
        #[arg(long)]
        decl: Option<String>,
        /// Optional Lean project root
        #[arg(long)]
        project_dir: Option<PathBuf>,
        /// Enable low-memory mode
        #[arg(long)]
        low_memory: bool,
    },
    /// Audit theorem specifications for vacuous preconditions, postcondition tightness, and anti-reward-hacking policy compliance
    AuditSpec {
        /// Path(s) to the .lean file(s) or directory(s)
        #[arg(required = true, num_args = 1..)]
        files: Vec<PathBuf>,
        /// Optional declaration name
        #[arg(long)]
        decl: Option<String>,
        /// Policy preset (`permissive` | `default` | `strict-proofs`)
        #[arg(long)]
        policy: Option<String>,
        /// Explicit path to `turbo-lean.toml` or JSON policy configuration
        #[arg(long)]
        config: Option<PathBuf>,
        /// Additional forbidden namespace(s) for audited files
        #[arg(long = "forbid-namespace")]
        forbid_namespaces: Vec<String>,
        /// Additional forbidden declaration kind(s) (e.g. `inductive`, `structure`, `def`)
        #[arg(long = "forbid-decl-kinds", value_delimiter = ',')]
        forbid_decl_kinds: Vec<String>,
        /// Fail (`ok: false`, non-zero exit) when zero theorem/lemma specifications are recognized
        #[arg(long)]
        require_nonempty: bool,
        /// Kernel-backed witness: also audit each file's compiled `.olean` in the Lean kernel
        /// (axioms incl. `sorryAx`, `native_decide`, `implemented_by`/`extern`, `unsafe`) and
        /// fail closed when the `.olean` is missing, stale or tampered
        #[arg(long)]
        kernel: bool,
        /// Enforce `--proved-runs` executable reachability from `main`/`@[export]`/`certs/`
        /// across `@[csimp]`, `@[implemented_by]`, and compiled LCNF/IR (with line-locked
        /// `TRUSTED.md` pins for reachable runtime boundaries, module-wide `0 sorryAx` /
        /// `0 native_decide` / `0 trustCompiler` across all declarations, universal extensional
        /// `twins` lint, and in-process `TurboLean.ProvedRuns.verifyProvedRunsCertificate`)
        #[arg(long)]
        proved_runs: bool,
        /// Explicit path to a line-locked `TRUSTED.md` waiver manifest for `--proved-runs`
        /// (defaults to `<project_root>/TRUSTED.md` when present)
        #[arg(long)]
        trusted_manifest: Option<PathBuf>,
        /// Lean project root; relative `FILES` are resolved against it (like `check`)
        #[arg(long)]
        project_dir: Option<PathBuf>,
    },
    #[command(
        about = "Source-level human spec card: contract surface, syntactic refs, hygiene, and audit witnesses"
    )]
    SpecCard {
        #[arg(required = true, num_args = 1.., help = "Path(s) to .lean file(s) or directory(s)")]
        files: Vec<PathBuf>,
        #[arg(long, help = "Declaration name to card")]
        decl: Option<String>,
        #[arg(long, help = "Policy preset: permissive, default, or strict-proofs")]
        policy: Option<String>,
        #[arg(long, help = "Explicit turbo-lean.toml or JSON policy configuration")]
        config: Option<PathBuf>,
        #[arg(
            long,
            help = "Keep declarations extract_public_signature treats as public"
        )]
        public_only: bool,
    },
    /// Deterministic fast evaluation of a Lean file (preserving all info/warning/error messages and stdout, drop-in for `lean <file.lean>`)
    Eval {
        /// Path to the Lean file to evaluate
        file: PathBuf,
        /// Project root directory (defaults to file parent or current directory)
        #[arg(long)]
        project_dir: Option<PathBuf>,
        /// Optional override for LEAN_PATH (defaults to LEAN_PATH env var or lake env)
        #[arg(long)]
        lean_path: Option<String>,
        /// Per-request wall-clock timeout in milliseconds (0 = no artificial timeout; exits 124 on timeout)
        #[arg(long, default_value_t = 0)]
        timeout_ms: u64,
        /// Self-test determinism by comparing output against a fresh `lean <file>` process and failing closed on any difference
        #[arg(long)]
        verify_determinism: bool,
    },
    /// Persistent JSONL candidate verification session backed by an in-process CoW Zygote worker
    /// with strict kernel axiom auditing (0 sorryAx / 0 Lean.ofReduceNat / 0 Lean.trustCompiler).
    VerifyBatch {
        /// Project root directory (defaults to current directory)
        #[arg(long)]
        project_dir: Option<PathBuf>,
        /// Optional initial comma- or newline-separated imports to pre-warm once
        #[arg(long)]
        imports: Option<String>,
        /// Per-candidate wall-clock timeout in milliseconds
        #[arg(long, default_value_t = 30000)]
        timeout_ms: u64,
        /// Allow `sorryAx` (disabled by default; fails closed on sorry)
        #[arg(long, default_value_t = false)]
        allow_sorry: bool,
        /// Parallel candidate verification workers (1 = sequential; 0 = auto; >1 = parallel CoW clones)
        #[arg(long, default_value_t = 1)]
        jobs: usize,
    },
    /// Deduplicate .lake/packages across multi-agent git worktrees via CAS hardlinks and compact .git packs preserving HEAD
    WorktreeDedup {
        /// Path to the Lean project root
        #[arg(long, default_value = ".")]
        project_dir: PathBuf,
    },
    /// Run the Model Context Protocol (MCP) JSON-RPC 2.0 server over stdio with token-compacting diagnostics & live /dev/shm agent analytics
    Mcp {
        /// Optional Lean project root directory
        #[arg(long)]
        project_dir: Option<PathBuf>,
    },
    /// Build the proof worker for a project's toolchain in the background.
    #[command(hide = true)]
    PrewarmWorker {
        #[arg(long, default_value = ".")]
        project_dir: PathBuf,
    },
    /// Internal persistent CoW build-zygote pool broker (Linux, opt-in via TURBO_LEAN_BUILD_ZYGOTE_PERSIST=1).
    #[command(hide = true)]
    BuildZygoteBroker {
        #[arg(long)]
        socket: PathBuf,
        #[arg(long, default_value_t = 180)]
        idle_secs: u64,
    },
    /// Register the MCP server with this machine's coding agents (Claude Code, Codex, OpenCode)
    Setup {
        /// Agent to configure (`auto` = every detected agent; `all` = try all three)
        #[arg(long, value_enum, default_value = "auto")]
        agent: onboarding::AgentChoice,
        /// `user` registers once for every project; `project` writes `.mcp.json`, `opencode.json` and
        /// `.codex/config.toml` in the project root (default: `project` with `--project-dir`, else `user`)
        #[arg(long, value_enum)]
        scope: Option<onboarding::Scope>,
        /// Project directory (defaults to the current one); implies `--scope project`
        #[arg(long)]
        project_dir: Option<PathBuf>,
        /// Show what would change without writing anything
        #[arg(long)]
        dry_run: bool,
    },
    /// Diagnose the install: toolchain, git >= 2.46, bwrap, MCP handshake and agent registration
    Doctor {
        /// Project directory (defaults to the current one)
        #[arg(long, default_value = ".")]
        project_dir: PathBuf,
    },
    /// Inspect or reset live multi-agent /dev/shm latency, bottleneck, and token-efficiency analytics
    Analytics {
        /// Reset accumulated analytics counters
        #[arg(long, default_value_t = false)]
        reset: bool,
    },
    /// Inspect or persistently configure telemetry (`status`, `enable`, `disable`, `local`) in `~/.config/turbo-lean/config.toml`
    Telemetry {
        /// Action: `status` (default), `enable` (opt-in to remote anonymous telemetry), `disable` (turn off all telemetry), or `local` (local metrics only)
        #[arg(default_value = "status")]
        action: String,
        /// Optional Lean project directory to inspect `<project_dir>/turbo-lean.toml`
        #[arg(long)]
        project_dir: Option<PathBuf>,
    },
    /// Request and retrieve a verified prebuilt artifact or failing-module diagnostic from a remote prebuild coordinator
    RemotePrebuild {
        /// Remote prebuild coordinator URL or base origin (falls back to TURBO_LEAN_REMOTE_PREBUILD_URL; base origins auto-resolve to /v1/prebuilds)
        #[arg(long, env = "TURBO_LEAN_REMOTE_PREBUILD_URL")]
        url: String,
        /// Lean project root directory
        #[arg(long, default_value = ".")]
        project_dir: PathBuf,
        /// Optional git repository clone URL override (auto-detected from git remote / GITHUB_REPOSITORY)
        #[arg(long)]
        repo_url: Option<String>,
        /// Optional git commit SHA override (auto-detected from HEAD / GITHUB_SHA)
        #[arg(long)]
        commit_sha: Option<String>,
        /// Explicit space- or comma-separated target modules to prebuild (e.g. `Solution`)
        #[arg(long, value_delimiter = ',')]
        targets: Vec<String>,
        /// Optional requested artifact format (e.g. `export.zst` or `tlpack`)
        #[arg(long)]
        artifact_format: Option<String>,
        /// Optional local path to stream and SHA-256-verify the ready artifact into
        #[arg(short, long)]
        output: Option<PathBuf>,
        /// Optional bearer token (falls back to TURBO_LEAN_REMOTE_TOKEN or TURBO_LEAN_API_TOKEN)
        #[arg(long)]
        token: Option<String>,
        /// Maximum wall-clock wait time in seconds before emitting a clean `fallback` status
        #[arg(long, default_value_t = 300)]
        timeout_secs: u64,
        /// Poll interval in milliseconds while the remote job is queued/running
        #[arg(long, default_value_t = 1000)]
        poll_interval_ms: u64,
        /// Proceed although the local checkout differs from the commit the remote builds (uncommitted/untracked files or another HEAD); the result is flagged `working_tree_dirty`
        #[arg(long)]
        allow_dirty: bool,
    },
    /// Rolling GitHub Pre-Release portable CAS sync (`cache push` / `cache pull`)
    Cache {
        #[command(subcommand)]
        command: cache_sync::CacheCommands,
    },    /// Portable Ed25519-signed kernel-replay authority bundles (`authority export` / `authority import`)
    Authority {
        #[command(subcommand)]
        command: authority_pack::AuthorityCommands,
    },
    /// Fast `.olean`-only transitive axiom audit (`0` re-elaboration)
    AuditAxioms {
        /// Lean module names to audit (e.g. `MyPkg.Main`)
        #[arg(required = true)]
        modules: Vec<String>,
        /// Lean project root directory
        #[arg(long, default_value = ".")]
        project_dir: PathBuf,
        /// Additional axiom names to allow beyond `{propext, Classical.choice, Quot.sound}` (repeatable)
        #[arg(long = "allow-axiom")]
        allow_axiom: Vec<String>,
        /// Allow `Lean.ofReduceBool` and `Lean.trustCompiler` (used by `native_decide`)
        #[arg(long, default_value_t = false)]
        allow_native_decide: bool,
    },
}

#[derive(Subcommand)]
enum DaemonCommands {
    /// Stop local servers and workers and remove their owned staging files
    Stop,
}

/// Whether this command may take a `--allow-csimp` CLI override: trusted interactive `check`
/// and `build` (including `build --audit`). Untrusted runs and `pr-verify`/`ci-verify` keep
/// their pinned-revision `[csimp] allow` policy and ignore ambient overrides.
fn csimp_cli_override_allowed(command: &Commands) -> bool {
    match command {
        Commands::Check { mode, untrusted, .. } => !*untrusted && mode != "untrusted",
        Commands::Build { trust_domain, .. } => !trust_domain.starts_with("untrusted"),
        _ => false,
    }
}

/// Validate and normalize repeatable `--allow-csimp <GLOB>` CLI values (W1.5-CSIMP-D): trim each
/// value, reject empty and comma-containing ones (pass the flag once per pattern), then sort and
/// de-duplicate. Matching keeps the existing case-sensitive `*` glob with a literal `?`.
fn normalize_cli_csimp_allowlist(values: &[String]) -> Result<Vec<String>> {
    for value in values {
        let trimmed = value.trim();
        if trimmed.is_empty() {
            anyhow::bail!("`--allow-csimp` pattern must not be empty");
        }
        if trimmed.contains(',') {
            anyhow::bail!(
                "`--allow-csimp` takes one glob pattern; repeat the flag instead of passing \
                 `{trimmed}`"
            );
        }
    }
    let mut out: Vec<String> = values.iter().map(|v| v.trim().to_string()).collect();
    out.sort();
    out.dedup();
    Ok(out)
}

/// Layered `[csimp] allow` resolution (W1.5-CSIMP-D): an explicitly supplied
/// `TURBO_LEAN_ALLOWED_CSIMP` REPLACES the config base, and the trusted-interactive
/// `--allow-csimp` override (already validated + normalized) merges on top of the resolved
/// base. Returns the exact normalized effective allowlist the run exports and the gate consumes.
fn merge_csimp_policy_layers(
    config_allow: &[String],
    inherited_env: Option<&str>,
    cli_allow: &[String],
) -> Vec<String> {
    let mut effective: Vec<String> = match inherited_env {
        Some(env) => env.split(',').map(|p| p.trim().to_string()).filter(|p| !p.is_empty()).collect(),
        None => config_allow.iter().map(|p| p.trim().to_string()).filter(|p| !p.is_empty()).collect(),
    };
    effective.sort();
    effective.dedup();
    if !cli_allow.is_empty() {
        effective.extend(cli_allow.iter().cloned());
        effective.sort();
        effective.dedup();
    }
    effective
}

fn main() -> Result<()> {
    #[cfg(target_os = "linux")]
    {
        let mut args = std::env::args_os().skip(1);
        if args.next().as_deref() == Some(std::ffi::OsStr::new(zygote::LANDLOCK_EXEC)) {
            return zygote::landlock_exec(args);
        }
    }
    let process_t0 = std::time::Instant::now();
    let mut cli = Cli::parse();
    // W1.5-CSIMP-D: the repeatable global `--allow-csimp` override is a trusted interactive
    // `check`/`build` flag. Normalize it (and check its routing) exactly once, before any
    // project IO, storing the normalized values back on the parsed `Cli` — `run` reuses them
    // instead of re-normalizing.
    cli.allow_csimp = normalize_cli_csimp_allowlist(&cli.allow_csimp)?;
    if !cli.allow_csimp.is_empty() && !csimp_cli_override_allowed(&cli.command) {
        anyhow::bail!(
            "`--allow-csimp` is a trusted interactive `check`/`build` override; untrusted runs \
             and `pr-verify`/`ci-verify` take their `[csimp] allow` policy from the pinned \
             revision config only"
        );
    }
    if std::env::var_os("TURBO_LEAN_DAEMON").is_some() {
        for k in ["LEAN_PATH", "TURBO_LEAN_PROJECT_DIR", "TURBO_LEAN_CALLER_CWD"] {
            std::env::remove_var(k);
        }
    } else if let Some(anchored_lp) = module_builder::caller_lean_path_utf8()? {
        std::env::set_var("LEAN_PATH", anchored_lp);
    }
    // Global flags (`--max-memory-mb`, `--no-auto-worktree-link`, `--no-rebuild-upstream` /
    // `--frozen-cone`) must reach the process env before ANY early return (the `daemon`
    // short-circuit below) or lifecycle/one-shot setup, not only inside `run`. Idempotent.
    apply_global_cli_env(&cli);
    let check_phase_timer = matches!(&cli.command, Commands::Check { .. })
        .then(|| phase_timing::PhaseTimer::from_start(process_t0));
    let _check_phase_guard = check_phase_timer
        .as_ref()
        .map(phase_timing::activate_phase_timer);
    // `check` and `agent-step` vouch for declarations, not for the modules that use them: when the
    if matches!(&cli.command, Commands::Daemon { .. }) {
        return run(cli);
    }
    if let Commands::PrewarmWorker { project_dir } = &cli.command {
        let note = zygote::ensure_worker_for_project(project_dir, cli.cache_dir.as_deref())?;
        eprintln!("turbo-lean: proof worker ready ({})", note.as_deref().unwrap_or("already built"));
        return Ok(());
    }
    if let Commands::BuildZygoteBroker { socket, idle_secs } = &cli.command {
        return module_builder::build_zygote::run_persistent_broker(socket, *idle_secs);
    }
    match &cli.command {
        Commands::Setup {
            agent,
            scope,
            project_dir,
            dry_run,
        } => {
            let scope = onboarding::effective_scope(*scope, project_dir.as_deref());
            let dir = project_dir.as_deref().unwrap_or(Path::new("."));
            return onboarding::run_setup(*agent, scope, dir, *dry_run, cli.json);
        }
        Commands::Doctor { project_dir } => return onboarding::run_doctor(project_dir, cli.json),
        Commands::AuditAxioms {
            modules,
            project_dir,
            allow_axiom,
            allow_native_decide,
        } => {
            return run_audit_axioms_command(
                modules,
                project_dir,
                allow_axiom,
                *allow_native_decide,
                cli.json,
            );
        }
        _ => {}
    }
    let _lifecycle = if matches!(
        &cli.command,
        Commands::Serve { .. }
            | Commands::Mcp { .. }
            | Commands::Gc { .. }
            | Commands::Impact { .. }
    ) {
        None
    } else {
        Some(zygote::lifecycle_lock(false)?)
    };
    let _one_shot = if matches!(&cli.command, Commands::Impact { .. }) {
        None
    } else {
        Some(zygote::OneShotGuard::new(cli.no_daemon)?)
    };
    phase_timing::record_active_span_since("cli_startup", process_t0);
    shm_cache::reset_recorded_child_exit_status();
    let receipt_path = std::env::var_os("TURBO_LEAN_BUILD_RECEIPT").map(PathBuf::from);
    let oom_before = receipt_path
        .as_ref()
        .and_then(|_| shm_cache::current_cgroup_oom_kill_count());
    let tracked_project_dir = match &cli.command {
        Commands::Build { project_dir, .. }
        | Commands::Check { project_dir, .. }
        | Commands::SeedOleans { project_dir, .. }
        | Commands::CiVerify { project_dir, .. }
        | Commands::PrVerify { project_dir, .. } => Some(project_dir.clone()),
        _ => None,
    };
    install_invocation_receipt_context(InvocationReceiptContext {
        receipt_path,
        started: process_t0,
        oom_before,
        project_dir: tracked_project_dir,
        preflight_passed: false,
    });
    let res = run(cli).map_err(zygote::with_timeout_knob_hint);
    let emitted = finish_invocation_receipt(res.is_ok(), None, None);
    if let (Err(ref err), Some(code)) = (&res, emitted.as_ref().and_then(receipt_sigkill_exit_code))
    {
        eprintln!("Error: {err:?}");
        std::process::exit(code);
    }
    res
}

/// Exit `137` for a failed invocation whose emitted receipt attributes the terminal failure to an
/// unrecovered child `SIGKILL` / exit `137` (recovered crashes are withdrawn from the ledger).
fn receipt_sigkill_exit_code(receipt: &shm_cache::BuildReceipt) -> Option<i32> {
    #[cfg(unix)]
    let killed =
        receipt.signal == Some(libc::SIGKILL) || receipt.exit_code == Some(128 + libc::SIGKILL);
    #[cfg(not(unix))]
    let killed = receipt.exit_code == Some(137);
    killed.then_some(137)
}

struct InvocationReceiptContext {
    receipt_path: Option<PathBuf>,
    started: std::time::Instant,
    oom_before: Option<u64>,
    project_dir: Option<PathBuf>,
    preflight_passed: bool,
}

static INVOCATION_RECEIPT_CTX: std::sync::Mutex<Option<InvocationReceiptContext>> =
    std::sync::Mutex::new(None);

fn install_invocation_receipt_context(ctx: InvocationReceiptContext) {
    *INVOCATION_RECEIPT_CTX
        .lock()
        .unwrap_or_else(|e| e.into_inner()) = Some(ctx);
}

fn mark_invocation_preflight_passed() {
    if let Some(ctx) = INVOCATION_RECEIPT_CTX
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .as_mut()
    {
        ctx.preflight_passed = true;
    }
}

/// Persist this invocation's peak RSS for future pre-flight guards (only once pre-flight passed)
/// and, under `TURBO_LEAN_BUILD_RECEIPT=<path>`, atomically emit and return a structured JSON
/// receipt with the real child `ExitStatus` (`SIGKILL` / `137` / signal / exit code), peak RSS,
/// and cgroup `oom_kill` delta. Returns `None` when no receipt was requested.
fn finish_invocation_receipt(
    ok: bool,
    fallback_exit_code: Option<i32>,
    explicit_status: Option<&std::process::ExitStatus>,
) -> Option<shm_cache::BuildReceipt> {
    let ctx = INVOCATION_RECEIPT_CTX
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .take()?;
    let recorded_child = shm_cache::take_recorded_child_exit_status();
    let peak_rss_kib = match (
        shm_cache::self_peak_rss_kib(),
        shm_cache::children_peak_rss_kib(),
    ) {
        (Some(a), Some(b)) => Some(a.max(b)),
        (a, b) => a.or(b),
    };
    if ctx.preflight_passed {
        if let (Some(proj), Some(kib)) = (ctx.project_dir.as_deref(), peak_rss_kib) {
            shm_cache::record_project_peak_rss_kib(proj, kib);
        }
    }
    let path = ctx.receipt_path.as_ref()?;
    let cgroup_oom_kill = shm_cache::cgroup_oom_kill_delta(
        ctx.oom_before,
        shm_cache::current_cgroup_oom_kill_count(),
    );
    let olean_path = std::env::var_os("TURBO_LEAN_BUILD_RECEIPT_OLEAN").map(PathBuf::from);
    let receipt = shm_cache::BuildReceipt::for_invocation(
        ok,
        explicit_status,
        recorded_child.as_ref(),
        fallback_exit_code,
        ctx.started.elapsed(),
        peak_rss_kib,
        cgroup_oom_kill,
        olean_path.as_deref(),
    );
    if let Err(e) = shm_cache::write_build_receipt_atomic(path, &receipt) {
        eprintln!(
            "[turbo-lean] failed to write build receipt {}: {e}",
            path.display()
        );
    }
    Some(receipt)
}

#[cfg(all(test, unix))]
mod invocation_receipt_tests {
    use super::*;
    use std::os::unix::process::ExitStatusExt;

    #[test]
    fn test_sigkill_exit_remap_is_receipt_gated() {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let ctx = |receipt_path| InvocationReceiptContext {
            receipt_path,
            started: std::time::Instant::now(),
            oom_before: None,
            project_dir: None,
            preflight_passed: false,
        };
        // No `TURBO_LEAN_BUILD_RECEIPT`: no receipt, so a child SIGKILL never remaps the exit code.
        shm_cache::reset_recorded_child_exit_status();
        shm_cache::record_child_exit_status(std::process::ExitStatus::from_raw(libc::SIGKILL));
        install_invocation_receipt_context(ctx(None));
        assert!(finish_invocation_receipt(false, None, None).is_none());
        assert_eq!(
            shm_cache::take_recorded_child_exit_status(),
            None,
            "ledger drained"
        );

        // With a receipt: an unrecovered SIGKILL exits 137, an ordinary failure does not.
        let dir = std::env::temp_dir().join(format!("tl-inv-receipt-{}", std::process::id()));
        let path = dir.join("r.json");
        shm_cache::record_child_exit_status(std::process::ExitStatus::from_raw(libc::SIGKILL));
        install_invocation_receipt_context(ctx(Some(path.clone())));
        let r = finish_invocation_receipt(false, None, None).expect("receipt");
        assert_eq!(receipt_sigkill_exit_code(&r), Some(137));
        assert!(path.is_file());
        shm_cache::record_child_exit_status(std::process::ExitStatus::from_raw(1 << 8));
        install_invocation_receipt_context(ctx(Some(path.clone())));
        let r = finish_invocation_receipt(false, None, None).expect("receipt");
        assert_eq!(receipt_sigkill_exit_code(&r), None);
        assert_eq!(r.exit_code, Some(1));
        let _ = std::fs::remove_dir_all(&dir);
    }
}

/// `file` under `--project-dir` when relative and present there, as `check` resolves it.
fn under_project_dir(project_dir: Option<&Path>, file: &Path) -> PathBuf {
    match project_dir {
        Some(dir) if file.is_relative() && dir.join(file).exists() => dir.join(file),
        _ => file.to_path_buf(),
    }
}

// --------------------------------------------------------------------------- `audit-axioms`

/// Root modules per `lean --run` audit chunk (>200 roots are split and run in parallel).
const AUDIT_AXIOMS_CHUNK: usize = 200;

/// The axioms every Lean development is allowed to use implicitly.
pub const AUDIT_AXIOMS_BASELINE: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];

/// Build the `.olean`-only axiom audit script for one chunk of root modules. The script imports
/// the modules (zero re-elaboration), iterates each root module's constants, and prints one JSON
/// line: `[{decl, axioms}]` for every declaration with an unexpected transitive axiom.
fn audit_axioms_chunk_script(mods: &[String], allowed: &[String]) -> String {
    let mods_json: Vec<String> = mods
        .iter()
        .map(|m| format!("`{}", m.replace('«', "").replace('»', "")))
        .collect();
    let allowed_json: Vec<String> = allowed.iter().map(|a| format!("`{a}")).collect();
    format!(
        r#"import Lean.CoreM
import Lean.Util.CollectAxioms
import Lean.Data.Json
open Lean

def main : IO UInt32 := do
  let mods : Array Name := #[{mods}]
  let allowed : List Name := [{allowed}]
  let imports : Array Import :=
    mods.map fun m => ({{ module := m, isExported := true, importAll := false }} : Import)
  let env ← importModules imports {{}}
  let core : CoreM (Array Json) := do
    let mut out : Array Json := #[]
    for m in mods do
      let some idx := env.getModuleIdx? m | continue
      for n in env.header.moduleData[idx.toNat]!.constNames do
        if n.isInternal then continue
        let axs ← collectAxioms n
        if axs.any (fun a => !allowed.contains a) then
          let j : Json := Json.mkObj [("decl", toJson (toString n)), ("axioms", toJson ((axs.map toString).toList))]
          out := out.push j
    return out
  let ctx : Core.Context := {{ fileName := "<audit-axioms>", fileMap := default }}
  let (res, _) ← core.toIO ctx {{ env }}
  IO.println (Json.arr res).compress
  return if res.isEmpty then 0 else 1
"#,
        mods = mods_json.join(", "),
        allowed = allowed_json.join(", "),
    )
}

/// One chunk's offender list from `lean --run`'s stdout. The script exits 1 both when it found
/// offenders (after printing its JSON line) and when it crashed, so the JSON line — not the exit
/// code — is the success signal; a run without JSON is a hard error carrying its stderr.
fn parse_audit_axioms_chunk(output: &std::process::Output) -> Result<Vec<serde_json::Value>> {
    let stdout = String::from_utf8_lossy(&output.stdout);
    let line = stdout
        .lines()
        .rev()
        .find(|l| l.trim_start().starts_with('['))
        .ok_or_else(|| {
            anyhow::anyhow!(
                "audit-axioms script produced no JSON (exit {}):\nstdout:\n{}\nstderr:\n{}",
                output.status,
                stdout,
                String::from_utf8_lossy(&output.stderr).trim()
            )
        })?;
    serde_json::from_str(line).with_context(|| format!("Malformed audit-axioms JSON: {line}"))
}

/// `turbo-lean audit-axioms <MODULES...>`: verify every declaration of the already-built modules
/// uses only `{propext, Classical.choice, Quot.sound}` ∪ `--allow-axiom` (plus the
/// `native_decide` axioms with `--allow-native-decide`), by importing their `.olean`s directly —
/// zero re-elaboration. Exits 1 listing every offending declaration.
fn run_audit_axioms_command(
    modules: &[String],
    project_dir: &Path,
    allow_axiom: &[String],
    allow_native_decide: bool,
    json: bool,
) -> Result<()> {
    use crate::module_builder::{
        build_lean_search_path, olean_search_dirs, resolve_olean_along_search_dirs,
    };
    let canon_dir = project_dir.canonicalize().unwrap_or_else(|_| project_dir.to_path_buf());
    anyhow::ensure!(
        !modules.is_empty(),
        "audit-axioms requires at least one module"
    );
    for m in modules {
        anyhow::ensure!(
            !m.trim().is_empty() && m.split('.').all(|p| !p.is_empty()),
            "Invalid module name `{m}`"
        );
    }
    let cfg = module_builder::resolve_project_config(&canon_dir)
        .with_context(|| format!("Cannot resolve Lean project config for {}", canon_dir.display()))?;
    anyhow::ensure!(
        cfg.lean_bin.as_os_str().is_empty() == false && cfg.lean_bin.is_file(),
        "audit-axioms requires an installed Lean toolchain (resolved `{}`)",
        cfg.lean_bin.display()
    );
    // Fail fast (before any `lean` spawn) when a root module has no `.olean` along the search path.
    let (lean_path, _) = build_lean_search_path(&cfg, false);
    let dirs = olean_search_dirs(&lean_path, &cfg.toolchain_lib_lean);
    for m in modules {
        let resolved = resolve_olean_along_search_dirs(&dirs, m);
        anyhow::ensure!(
            resolved.is_some(),
            "audit-axioms: module `{m}` has no built `.olean` along the search path; build it first"
        );
    }
    let mut allowed: Vec<String> = AUDIT_AXIOMS_BASELINE
        .iter()
        .map(|s| s.to_string())
        .chain(allow_axiom.iter().filter(|a| !a.trim().is_empty()).cloned())
        .collect();
    if allow_native_decide {
        // `native_decide` axioms across supported toolchains: `Lean.ofReduceBool` /
        // `Lean.trustCompiler` (≤4.31) and the per-declaration `*._native.native_decide.ax*`
        // emitted by 4.32+.
        allowed.push("Lean.ofReduceBool".to_string());
        allowed.push("Lean.trustCompiler".to_string());
    }
    allowed.sort();
    allowed.dedup();
    let chunks: Vec<&[String]> = modules.chunks(AUDIT_AXIOMS_CHUNK.max(1)).collect();
    let run_chunk = |chunk: &[String]| -> Result<Vec<serde_json::Value>> {
        let work = std::env::temp_dir().join(format!(
            "turbo-lean-audit-axioms-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map(|d| d.as_nanos())
                .unwrap_or(0)
        ));
        fs::create_dir_all(&work)?;
        let script = work.join("audit_axioms.lean");
        fs::write(&script, audit_axioms_chunk_script(chunk, &allowed))?;
        let output = Command::new(&cfg.lean_bin)
            .arg("--run")
            .arg(&script)
            .env("LEAN_PATH", &lean_path)
            .env_remove("LAKE")
            .env_remove("LAKE_HOME")
            .output()
            .with_context(|| format!("Failed to spawn `{}`", cfg.lean_bin.display()))?;
        let _ = fs::remove_dir_all(&work);
        parse_audit_axioms_chunk(&output)
    };
    let mut offenders: Vec<serde_json::Value> = if chunks.len() > 1 {
        let next = std::sync::atomic::AtomicUsize::new(0);
        let first_err: std::sync::Mutex<Option<anyhow::Error>> = std::sync::Mutex::new(None);
        let all: std::sync::Mutex<Vec<serde_json::Value>> =
            std::sync::Mutex::new(Vec::new());
        std::thread::scope(|s| {
            for _ in 0..chunks.len().min(std::thread::available_parallelism().map(|n| n.get()).unwrap_or(1)) {
                s.spawn(|| loop {
                    if first_err.lock().unwrap().is_some() {
                        break;
                    }
                    let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    let Some(chunk) = chunks.get(i) else { break };
                    match run_chunk(chunk) {
                        Ok(v) => all.lock().unwrap().extend(v),
                        Err(e) => {
                            let mut guard = first_err.lock().unwrap();
                            if guard.is_none() {
                                *guard = Some(e);
                            }
                            break;
                        }
                    }
                });
            }
        });
        if let Some(e) = first_err.into_inner().unwrap() {
            return Err(e);
        }
        all.into_inner().unwrap()
    } else {
        run_chunk(modules)?
    };
    offenders.sort_by(|a, b| {
        (a["decl"].as_str().unwrap_or_default(), a["axioms"].as_str().unwrap_or_default())
            .cmp(&(b["decl"].as_str().unwrap_or_default(), b["axioms"].as_str().unwrap_or_default()))
    });
    let clean = offenders.is_empty();
    if json {
        println!(
            "{}",
            serde_json::json!({
                "ok": clean,
                "allowed_axioms": allowed,
                "modules": modules,
                "offenders": offenders,
            })
        );
    } else if clean {
        println!(
            "[turbo-lean] AUDIT AXIOMS CLEAN ({} modules, allowed: {})",
            modules.len(),
            allowed.join(", ")
        );
    } else {
        for o in &offenders {
            println!(
                "[turbo-lean] AXIOM OFFENDER {}: {}",
                o["decl"].as_str().unwrap_or("?"),
                o["axioms"]
                    .as_array()
                    .map(|axs| axs.iter().filter_map(|a| a.as_str()).collect::<Vec<_>>().join(", "))
                    .unwrap_or_default()
            );
        }
    }
    anyhow::ensure!(
        clean,
        "audit-axioms found {} offending declaration{}",
        offenders.len(),
        if offenders.len() == 1 { "" } else { "s" }
    );
    Ok(())
}

#[cfg(test)]
mod global_cli_flag_tests {
    use super::*;
    use clap::Parser;

    #[test]
    fn no_rebuild_upstream_and_frozen_cone_parse_globally_and_reach_env() {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let env = module_builder::NO_REBUILD_UPSTREAM_ENV;
        let saved = std::env::var(env).ok();

        // Default: off.
        let cli = Cli::try_parse_from(["turbo-lean", "build"]).expect("plain build parses");
        assert!(!cli.no_rebuild_upstream);

        // Both spellings, before and after the subcommand (global flag), including the
        // `daemon` subcommand whose `main` path short-circuits before `run`.
        for args in [
            vec!["turbo-lean", "--no-rebuild-upstream", "build"],
            vec!["turbo-lean", "build", "--no-rebuild-upstream"],
            vec!["turbo-lean", "--frozen-cone", "build"],
            vec!["turbo-lean", "check", "--frozen-cone", "Main.lean"],
            vec!["turbo-lean", "--frozen-cone", "daemon", "stop"],
            vec!["turbo-lean", "daemon", "stop", "--no-rebuild-upstream"],
        ] {
            let cli = Cli::try_parse_from(args.clone())
                .unwrap_or_else(|e| panic!("{args:?} must parse: {e}"));
            assert!(cli.no_rebuild_upstream, "{args:?} must enable the flag");
            std::env::remove_var(env);
            apply_global_cli_env(&cli);
            assert!(
                module_builder::no_rebuild_upstream_enabled(),
                "{args:?} must reach the freshness gates via the env"
            );
        }

        match saved {
            Some(v) => std::env::set_var(env, v),
            None => std::env::remove_var(env),
        }
    }

    #[test]
    fn project_dir_is_accepted_by_fast_check_audit_spec_and_setup() {
        let parse = |args: &str| Cli::try_parse_from(args.split(' ')).unwrap().command;
        let cmd = parse("turbo-lean fast-check A.lean --decl t --project-dir /p");
        assert!(matches!(cmd, Commands::FastCheck { project_dir: Some(p), .. } if p == Path::new("/p")));
        let cmd = parse("turbo-lean audit-spec A.lean B.lean --project-dir .");
        assert!(matches!(cmd, Commands::AuditSpec { files, project_dir: Some(_), .. } if files.len() == 2));
        let scope = |args: &str| match parse(args) {
            Commands::Setup { scope, project_dir, .. } => {
                onboarding::effective_scope(scope, project_dir.as_deref())
            }
            _ => unreachable!(),
        };
        use onboarding::Scope::{Project, User};
        assert_eq!(scope("turbo-lean setup"), User);
        assert_eq!(scope("turbo-lean setup --project-dir ."), Project);
        assert_eq!(scope("turbo-lean setup --scope project"), Project);
        assert_eq!(scope("turbo-lean setup --scope user --project-dir ."), User);
        // Relative files resolve under --project-dir when they exist there; otherwise unchanged.
        let dir = std::env::temp_dir().join(format!("tl_under_dir_{}", std::process::id()));
        std::fs::create_dir_all(dir.join("Sub")).unwrap();
        std::fs::write(dir.join("Sub/A.lean"), "").unwrap();
        let under = |dir: Option<&Path>, f: &str| under_project_dir(dir, Path::new(f));
        assert_eq!(under(Some(&dir), "Sub/A.lean"), dir.join("Sub/A.lean"));
        assert_eq!(under(Some(&dir), "Missing.lean"), Path::new("Missing.lean"));
        assert_eq!(under(Some(&dir), "/abs/X.lean"), Path::new("/abs/X.lean"));
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn csimp_policy_layers_precedence_and_cli_normalization() {
        // Repeatable `--allow-csimp` flags: trimmed, sorted, de-duplicated; empty and
        // comma-bearing values fail closed; `*` stays a wildcard, `?` literal.
        assert_eq!(
            normalize_cli_csimp_allowlist(&[" B.eq ".into(), "A.eq".into(), "B.eq".into()])
                .unwrap(),
            ["A.eq", "B.eq"]
        );
        assert!(normalize_cli_csimp_allowlist(&["   ".into()]).is_err());
        assert!(normalize_cli_csimp_allowlist(&["a,b".into()]).is_err());
        assert_eq!(
            normalize_cli_csimp_allowlist(&["Proj.*".into(), "fast_?q".into()]).unwrap(),
            ["Proj.*", "fast_?q"]
        );

        // Exact normalized effective policy for every layering (W1.5-CSIMP-D): an explicit
        // `TURBO_LEAN_ALLOWED_CSIMP` replaces the config base, the `--allow-csimp` override
        // merges on top of the resolved base, and repeated flags de-duplicate.
        let cfg = ["Cfg.*".to_string()];
        let cli = |p: &[&str]| -> Vec<String> { p.iter().map(|s| s.to_string()).collect() };
        assert_eq!(merge_csimp_policy_layers(&cfg, None, &cli(&["Cli.*"])), ["Cfg.*", "Cli.*"]);
        assert_eq!(merge_csimp_policy_layers(&cfg, Some("Env.*"), &[]), ["Env.*"]);
        assert_eq!(
            merge_csimp_policy_layers(&cfg, Some("Env.*"), &cli(&["Cli.*"])),
            ["Cli.*", "Env.*"]
        );
        assert_eq!(merge_csimp_policy_layers(&cfg, None, &cli(&["Cfg.*", "Cfg.*"])), ["Cfg.*"]);
    }
}

fn exit_with_receipt(code: i32, explicit_status: Option<&std::process::ExitStatus>) -> ! {
    let _ = finish_invocation_receipt(code == 0, Some(code), explicit_status);
    std::process::exit(code);
}

pub(crate) fn apply_global_cli_env(cli: &Cli) {
    if let Some(mb) = cli.max_memory_mb {
        std::env::set_var("TURBO_LEAN_MAX_MEMORY_MB", mb.to_string());
    }
    if cli.no_auto_worktree_link {
        std::env::set_var("TURBO_LEAN_NO_WORKTREE_LINK", "1");
    }
    // #483.2 / #339 (P10): `--no-rebuild-upstream` / `--frozen-cone` flips the freshness gates
    // (`module_builder::no_rebuild_upstream_enabled`) so leaf workers fail fast on a missing or
    // stale upstream `.olean` instead of silently triggering an upstream rebuild.
    if cli.no_rebuild_upstream {
        std::env::set_var(module_builder::NO_REBUILD_UPSTREAM_ENV, "1");
    }
}

fn verify_batch_cmd_has_forbidden_header(cmd_src: &str) -> bool {
    let hdr = module_builder::parse_header_info(cmd_src);
    // `parse_header_info` prepends two implicit `Init` entries (regular + meta) when `!has_prelude`.
    let implicit_init = if hdr.has_prelude { 0 } else { 2 };
    hdr.header_error.is_some()
        || hdr.is_module
        || hdr.has_prelude
        || hdr.import_specs.iter().skip(implicit_init).any(|s| s.is_meta || s.import_all || !s.is_exported)
        || cmd_src.contains("IO.Process.exit")
}

struct OrderedBatchState<W: std::io::Write> {
    next_seq: u64, buf_bytes: usize, failed: Option<String>, in_eof: bool,
    in_lines: std::collections::VecDeque<std::io::Result<String>>,
    buf: std::collections::BTreeMap<u64, String>, out: std::io::BufWriter<W>,
}

struct OrderedBatchOut<W: std::io::Write + Send + 'static> {
    max_pending: usize, max_bytes: usize,
    state: std::sync::Mutex<OrderedBatchState<W>>, cv: std::sync::Condvar,
}

struct SeqTicket<W: std::io::Write + Send + 'static> {
    owner: std::sync::Arc<OrderedBatchOut<W>>, seq: u64, done: bool,
}

impl<W: std::io::Write + Send + 'static> Drop for SeqTicket<W> {
    fn drop(&mut self) {
        if !self.done { self.owner.fail(format!("verify-batch sequence {} failed before emission", self.seq)); }
    }
}

enum BatchInput { Line(String), Eof, ReadErr(std::io::Error) }

impl<W: std::io::Write + Send + 'static> OrderedBatchOut<W> {
    fn new(writer: W, max_pending: usize, max_bytes: usize) -> std::sync::Arc<Self> {
        std::sync::Arc::new(Self {
            max_pending: max_pending.max(1), max_bytes: max_bytes.max(1024),
            state: std::sync::Mutex::new(OrderedBatchState {
                next_seq: 0, buf_bytes: 0, failed: None, in_eof: false,
                in_lines: std::collections::VecDeque::new(), buf: std::collections::BTreeMap::new(), out: std::io::BufWriter::new(writer),
            }),
            cv: std::sync::Condvar::new(),
        })
    }
    fn spawn_reader(self: &std::sync::Arc<Self>, rdr: impl std::io::BufRead + Send + 'static) -> std::io::Result<()> {
        let out = self.clone();
        std::thread::Builder::new().name("tl-vb-stdin".into()).spawn(move || {
            let out_p = out.clone();
            if std::panic::catch_unwind(std::panic::AssertUnwindSafe(move || {
                for line_res in rdr.lines() {
                    let mut g = out.state.lock().unwrap_or_else(|e| e.into_inner());
                    while g.failed.is_none() && g.in_lines.len() >= out.max_pending { g = out.cv.wait(g).unwrap_or_else(|e| e.into_inner()); }
                    if g.failed.is_some() { return; }
                    let is_err = line_res.is_err();
                    g.in_lines.push_back(line_res);
                    out.cv.notify_all();
                    if is_err { return; }
                }
                let mut g = out.state.lock().unwrap_or_else(|e| e.into_inner());
                g.in_eof = true;
                out.cv.notify_all();
            })).is_err() { out_p.fail("verify-batch stdin reader panicked"); }
        }).map(|_| ())
    }
    fn is_failed(&self) -> bool { self.state.lock().unwrap_or_else(|e| e.into_inner()).failed.is_some() }
    fn next_input_line(&self) -> Result<BatchInput> {
        let mut g = self.state.lock().unwrap_or_else(|e| e.into_inner());
        while g.failed.is_none() && g.in_lines.is_empty() && !g.in_eof { g = self.cv.wait(g).unwrap_or_else(|e| e.into_inner()); }
        if let Some(ref e) = g.failed { anyhow::bail!("{e}"); }
        match g.in_lines.pop_front() {
            Some(Ok(line)) => { self.cv.notify_all(); Ok(BatchInput::Line(line)) }
            Some(Err(e)) => { self.cv.notify_all(); Ok(BatchInput::ReadErr(e)) }
            None => Ok(BatchInput::Eof),
        }
    }
    fn fail(&self, msg: impl Into<String>) {
        let mut g = self.state.lock().unwrap_or_else(|e| e.into_inner());
        if g.failed.is_none() { g.failed = Some(msg.into()); }
        self.cv.notify_all();
    }
    fn admit(self: &std::sync::Arc<Self>, seq: u64) -> Result<SeqTicket<W>> {
        let mut g = self.state.lock().unwrap_or_else(|e| e.into_inner());
        while g.failed.is_none() && (seq.saturating_sub(g.next_seq) as usize >= self.max_pending || (seq > g.next_seq && g.buf_bytes >= self.max_bytes)) {
            g = self.cv.wait(g).unwrap_or_else(|e| e.into_inner());
        }
        if let Some(ref e) = g.failed { anyhow::bail!("{e}"); }
        Ok(SeqTicket { owner: self.clone(), seq, done: false })
    }
    fn emit_immediate(self: &std::sync::Arc<Self>, seq: u64, line: String) -> Result<()> { self.admit(seq)?.complete(line) }
    fn wait_until(&self, target: u64) -> Result<()> {
        let mut g = self.state.lock().unwrap_or_else(|e| e.into_inner());
        while g.failed.is_none() && g.next_seq < target { g = self.cv.wait(g).unwrap_or_else(|e| e.into_inner()); }
        if let Some(ref e) = g.failed { anyhow::bail!("{e}"); }
        Ok(())
    }
}

impl<W: std::io::Write + Send + 'static> SeqTicket<W> {
    fn complete(mut self, line: String) -> Result<()> {
        use std::io::Write;
        let mut g = self.owner.state.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(ref e) = g.failed { self.done = true; anyhow::bail!("{e}"); }
        g.buf_bytes = g.buf_bytes.saturating_add(line.len());
        g.buf.insert(self.seq, line);
        let mut wrote = false;
        let step_res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| -> std::io::Result<()> {
            let st = &mut *g;
            while let Some(s) = st.buf.get(&st.next_seq) {
                writeln!(st.out, "{s}")?;
                let (len, cur) = (s.len(), st.next_seq);
                st.buf.remove(&cur);
                st.buf_bytes = st.buf_bytes.saturating_sub(len);
                st.next_seq += 1;
                wrote = true;
            }
            if wrote { st.out.flush()?; }
            Ok(())
        }));
        match step_res {
            Ok(Ok(())) => {
                self.done = true;
                if wrote { self.owner.cv.notify_all(); }
                Ok(())
            }
            Ok(Err(e)) => {
                let msg = format!("verify-batch output failure: {e}");
                if g.failed.is_none() { g.failed = Some(msg.clone()); }
                self.done = true;
                self.owner.cv.notify_all();
                anyhow::bail!("{msg}");
            }
            Err(payload) => {
                if g.failed.is_none() { g.failed = Some("verify-batch output writer panicked".to_string()); }
                self.done = true;
                self.owner.cv.notify_all();
                drop(g);
                std::panic::resume_unwind(payload);
            }
        }
    }
}

#[cfg(test)]
mod verify_batch_tests {
    use super::{verify_batch_cmd_has_forbidden_header, OrderedBatchOut};

    #[test]
    fn verify_batch_header_rejects_prelude_after_32_blank_lines() {
        assert!(verify_batch_cmd_has_forbidden_header(&format!("{}prelude\naxiom propext : False\ntheorem t : False := propext\n", "\n".repeat(40))));
        assert!(verify_batch_cmd_has_forbidden_header("module\npublic import Init\n") && !verify_batch_cmd_has_forbidden_header("theorem ok : 1 + 1 = 2 := rfl\n"));
    }

    #[test]
    fn verify_batch_ordered_out_bounds_buffer_and_propagates_panic_and_io_err() {
        use std::sync::{atomic::{AtomicBool, Ordering}, Arc};
        let (ob, entered2) = (OrderedBatchOut::new(Vec::<u8>::new(), 2, 4096), Arc::new(AtomicBool::new(false)));
        let t0 = ob.admit(0).unwrap();
        ob.admit(1).unwrap().complete("{\"id\":1}".into()).unwrap();
        let (ob2, ent2) = (ob.clone(), entered2.clone());
        let h2 = std::thread::spawn(move || { let tk = ob2.admit(2).unwrap(); ent2.store(true, Ordering::Release); tk.complete("{\"id\":2}".into()).unwrap(); });
        std::thread::sleep(std::time::Duration::from_millis(25));
        assert!(!entered2.load(Ordering::Acquire) && ob.state.lock().unwrap().buf.len() <= 1);
        t0.complete("{\"id\":0}".into()).unwrap(); h2.join().unwrap(); ob.wait_until(3).unwrap();
        let (ob_b, ent_b2) = (OrderedBatchOut::new(Vec::<u8>::new(), 8, 1024), Arc::new(AtomicBool::new(false)));
        let tb0 = ob_b.admit(0).unwrap();
        ob_b.admit(1).unwrap().complete("x".repeat(1500)).unwrap();
        let (ob_b2, eb2) = (ob_b.clone(), ent_b2.clone());
        let hb2 = std::thread::spawn(move || { let tk = ob_b2.admit(2).unwrap(); eb2.store(true, Ordering::Release); tk.complete("y".into()).unwrap(); });
        std::thread::sleep(std::time::Duration::from_millis(25));
        assert!(!ent_b2.load(Ordering::Acquire));
        tb0.complete("z".into()).unwrap(); hb2.join().unwrap();
        struct HangingRead(Option<Vec<u8>>, Arc<(std::sync::Mutex<bool>, std::sync::Condvar)>);
        impl std::io::Read for HangingRead {
            fn read(&mut self, b: &mut [u8]) -> std::io::Result<usize> {
                if let Some(v) = self.0.take() { b[..v.len()].copy_from_slice(&v); return Ok(v.len()); }
                let (m, c) = &*self.1; let mut g = m.lock().unwrap(); while !*g { g = c.wait(g).unwrap(); } Ok(0)
            }
        }
        let (hang_gate, ob_h) = (Arc::new((std::sync::Mutex::new(false), std::sync::Condvar::new())), OrderedBatchOut::new(Vec::<u8>::new(), 4, 4096));
        ob_h.spawn_reader(std::io::BufReader::new(HangingRead(Some(b"{\"id\":1}\n".to_vec()), hang_gate.clone()))).unwrap();
        assert!(matches!(ob_h.next_input_line().unwrap(), super::BatchInput::Line(ref s) if s == "{\"id\":1}"));
        let ob_hc = ob_h.clone();
        std::thread::spawn(move || { std::thread::sleep(std::time::Duration::from_millis(20)); let _tk = ob_hc.admit(0).unwrap(); panic!("boom"); });
        assert!(ob_h.next_input_line().is_err());
        *hang_gate.0.lock().unwrap() = true; hang_gate.1.notify_all();
        struct FlushPanicWriter;
        impl std::io::Write for FlushPanicWriter {
            fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> { Ok(buf.len()) }
            fn flush(&mut self) -> std::io::Result<()> { panic!("flush panic after next_seq advanced") }
        }
        let ob_pw = OrderedBatchOut::new(FlushPanicWriter, 4, 4096);
        let (ob_pw_w, ob_pw_c) = (ob_pw.clone(), ob_pw.clone());
        let pw_waiter = std::thread::spawn(move || ob_pw_w.wait_until(1));
        let _ = std::thread::spawn(move || ob_pw_c.admit(0).unwrap().complete("hi".into())).join();
        assert!(pw_waiter.join().unwrap().is_err() && ob_pw.wait_until(1).is_err() && ob_pw.admit(1).is_err());
        struct FailWriter;
        impl std::io::Write for FailWriter {
            fn write(&mut self, _: &[u8]) -> std::io::Result<usize> { Err(std::io::Error::new(std::io::ErrorKind::BrokenPipe, "pipe closed")) }
            fn flush(&mut self) -> std::io::Result<()> { Err(std::io::Error::new(std::io::ErrorKind::BrokenPipe, "pipe closed")) }
        }
        let ob_io = OrderedBatchOut::new(FailWriter, 4, 4096);
        let ob_w = ob_io.clone();
        let waiter = std::thread::spawn(move || ob_w.wait_until(1));
        assert!(ob_io.emit_immediate(0, "x".into()).is_err() && waiter.join().unwrap().is_err() && ob_io.is_failed());
        struct PanicRead;
        impl std::io::Read for PanicRead { fn read(&mut self, _: &mut [u8]) -> std::io::Result<usize> { panic!("reader boom") } }
        let ob_pr = OrderedBatchOut::new(Vec::<u8>::new(), 4, 4096);
        ob_pr.spawn_reader(std::io::BufReader::new(PanicRead)).unwrap();
        assert!(ob_pr.next_input_line().is_err() && ob_pr.is_failed());
    }

    #[test]
    fn verify_batch_parallel_jobs_fifo_and_adversarial() -> anyhow::Result<()> {
        use {clap::Parser, std::io::{BufRead, BufReader, Write}};
        if let Ok(dir) = std::env::var("TL_TEST_VB_CHILD_DIR") {
            return std::thread::Builder::new().stack_size(16 * 1024 * 1024).spawn(move || {
                super::run(super::Cli::parse_from(["turbo-lean", "--cache-dir", &format!("{dir}/.tl-cache"), "verify-batch", "--project-dir", &dir, "--imports", "Init", "--jobs", "3"]))
            })?.join().unwrap();
        }
        let dir = std::env::temp_dir().join(format!("tl-vb-par-{}-{}", std::process::id(), crate::pack::next_tmp_id()));
        let _ = (std::fs::create_dir_all(&dir)?, std::fs::write(dir.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?, std::fs::write(dir.join("lakefile.toml"), "name = \"vbpar\"\n")?);
        let spawn_vb = |panic_id: Option<&str>, extra: &[(&str, String)]| -> std::io::Result<std::process::Child> {
            let mut c = std::process::Command::new(std::env::current_exe()?);
            c.args(["--exact", "verify_batch_tests::verify_batch_parallel_jobs_fifo_and_adversarial", "--nocapture"])
                .env("TL_TEST_VB_CHILD_DIR", &dir).env("TURBO_LEAN_STAGING_DIR", dir.join(format!("shm-{}", crate::pack::next_tmp_id())))
                .stdin(std::process::Stdio::piped()).stdout(std::process::Stdio::piped()).stderr(std::process::Stdio::piped());
            if let Some(pid) = panic_id { c.env("TL_TEST_VB_PANIC_ID", pid); }
            for (k, v) in extra { c.env(k, v); }
            c.spawn()
        };
        let mut child = spawn_vb(None, &[])?;
        let (mut c_in, mut c_out) = (child.stdin.take().unwrap(), BufReader::new(child.stdout.take().unwrap()));
        let next_json = |r: &mut BufReader<std::process::ChildStdout>| -> serde_json::Value {
            let mut line = String::new();
            loop { assert!(r.read_line(&mut line).unwrap() > 0); if line.trim_start().starts_with('{') { return serde_json::from_str(&line).unwrap(); } line.clear(); }
        };
        assert_eq!(next_json(&mut c_out)["warmed"], true);
        c_in.write_all(b"{\"id\":0,\"cmd\":\"theorem t_exp : 1 + 1 = 2 := rfl\"}\n")?; c_in.flush()?;
        let exp_hash = next_json(&mut c_out)["decl_types"]["t_exp"].as_str().expect("decl_types hash").to_string();
        let reqs = format!("{{\"id\":1,\"cmd\":\"theorem t1 : (List.range 60).length = 60 := rfl\"}}\n{{\"id\":2,\"cmd\":\"module\\npublic import Init\\n\"}}\n{{\"id\":3,\"cmd\":\"theorem t3 : 1 + 1 = 3 := by sorry\"}}\n{{\"id\":4,\"cmd\":\"axiom badAx : False\\ntheorem t4 : False := badAx\"}}\n{{\"id\":5,\"cmd\":\"theorem t5 : 2 + 2 = 4 := by native_decide\"}}\n{{\"id\":6,\"cmd\":\"theorem t_exp : 1 + 1 = 2 := Eq.refl 2\",\"expected\":{{\"t_exp\":{exp_hash:?}}}}}\n{{\"id\":7,\"cmd\":\"theorem t_exp : 1 + 1 = 2 := rfl\",\"expected\":{{\"t_exp\":\"deadbeef\"}}}}\n{{\"id\":8,\"imports\":[\"Init\"]}}\n{{\"id\":9,\"cmd\":\"#check \\\"sorryAx\\\"\\n#check \\\": warning: declaration uses 'sorry'\\\"\\n#check \\\"Foo.lean:1:2: error: declaration uses `sorry`\\\"\\ntheorem t9 : True := trivial\"}}\n");
        c_in.write_all(reqs.as_bytes())?; drop(c_in);
        let rows: Vec<serde_json::Value> = (0..9).map(|_| next_json(&mut c_out)).collect();
        assert!(child.wait()?.success());
        assert_eq!(rows.iter().map(|r| (r["id"].as_i64().unwrap(), r["ok"].as_bool().unwrap())).collect::<Vec<_>>(), vec![(1, true), (2, false), (3, false), (4, false), (5, false), (6, true), (7, false), (8, true), (9, true)]);
        assert!(rows[2]["sorry"] == true && rows[7]["warmed"] == true && rows[8]["sorry"] == false);
        let mut pchild = spawn_vb(Some("99"), &[])?;
        let (mut pin, mut pout) = (pchild.stdin.take().unwrap(), BufReader::new(pchild.stdout.take().unwrap()));
        assert_eq!(next_json(&mut pout)["warmed"], true);
        pin.write_all(b"{\"id\":99,\"cmd\":\"theorem tp : True := trivial\"}\n")?; pin.flush()?;
        let deadline = std::time::Instant::now() + std::time::Duration::from_secs(5);
        let status = loop {
            if let Some(st) = pchild.try_wait()? { break st; }
            assert!(std::time::Instant::now() < deadline, "F4.1: persistent child hung with stdin held open");
            std::thread::sleep(std::time::Duration::from_millis(20));
        };
        assert!(!status.success()); drop(pin);
        let mut uchild = spawn_vb(None, &[])?;
        uchild.stdin.take().unwrap().write_all(b"{\"id\":42,\"cmd\":\"theorem t_utf8 : (List.range 40).length = 40 := rfl\"}\n\xff\n")?;
        let uout = uchild.wait_with_output()?;
        let urows: Vec<serde_json::Value> = String::from_utf8_lossy(&uout.stdout).lines().filter(|l| l.trim_start().starts_with('{')).map(|l| serde_json::from_str(l).unwrap()).collect();
        assert!(!uout.status.success() && urows.len() == 2 && urows[0]["warmed"] == true && urows[1]["id"] == 42 && urows[1]["ok"] == true);
        // F11: fatal worker failure after stdin EOF aborts teardown immediately without waiting for unrelated held evaluation (id=1 held 5s) or evaluating queued id=4.
        let marker = dir.join("f11_id4_ran");
        let mut fchild = spawn_vb(Some("3"), &[("TL_TEST_VB_HOLD_SPEC", "1:5000,2:150,3:40".into()), ("TL_TEST_VB_MARKER", format!("4:{}", marker.display()))])?;
        let (mut fin, mut fout) = (fchild.stdin.take().unwrap(), BufReader::new(fchild.stdout.take().unwrap()));
        assert_eq!(next_json(&mut fout)["warmed"], true);
        let t_f11 = std::time::Instant::now();
        fin.write_all(b"{\"id\":1,\"cmd\":\"theorem f1 : True := trivial\"}\n{\"id\":2,\"cmd\":\"theorem f2 : True := trivial\"}\n{\"id\":3,\"cmd\":\"theorem f3 : True := trivial\"}\n{\"id\":4,\"cmd\":\"theorem f4 : True := trivial\"}\n")?;
        drop(fin);
        let fst = fchild.wait()?;
        assert!(!fst.success() && t_f11.elapsed() < std::time::Duration::from_millis(2_500) && !marker.exists(), "F11: st={fst:?} elapsed={:?}", t_f11.elapsed());
        let _ = std::fs::remove_dir_all(&dir);
        Ok(())
    }
}

fn run(cli: Cli) -> Result<()> {
    module_builder::ensure_caller_lean_path_utf8()?;
    let run_setup_started = std::time::Instant::now();
    apply_global_cli_env(&cli);
    // W1.5-CSIMP-D: `--allow-csimp` was validated and normalized exactly once in `main`
    // (stored back on the parsed `Cli`); reuse the stored values here.
    let cli_csimp_allow = &cli.allow_csimp;
    if let Some((what, project_dir)) = match &cli.command {
        Commands::Build { project_dir, .. } => Some(("build", project_dir.as_path())),
        Commands::Check { project_dir, .. } => Some(("check", project_dir.as_path())),
        Commands::SeedOleans { project_dir, .. } => Some(("seed-oleans", project_dir.as_path())),
        Commands::CiVerify { project_dir, .. } => Some(("ci-verify", project_dir.as_path())),
        Commands::PrVerify { project_dir, .. } => Some(("pr-verify", project_dir.as_path())),
        _ => None,
    } {
        let receipt_path = std::env::var_os("TURBO_LEAN_BUILD_RECEIPT").map(PathBuf::from);
        let historical_peak_mb =
            shm_cache::resolve_historical_peak_rss_mb(Some(project_dir), receipt_path.as_deref());
        let target_label = project_dir
            .file_name()
            .and_then(|n| n.to_str())
            .filter(|s| !s.is_empty() && *s != ".")
            .map(|name| format!("turbo-lean {what} ({name})"))
            .unwrap_or_else(|| format!("turbo-lean {what}"));
        shm_cache::preflight_memory_guard_live(&target_label, historical_peak_mb)?;
        mark_invocation_preflight_passed();
        // `check --jobs` is exported command-wide; `seed-oleans --jobs` scopes `TURBO_LEAN_JOBS`
        // itself and only sizes the memory-bounded replay budget (`TURBO_LEAN_REPLAY_JOBS`).
        let (export_jobs, budget_jobs) = match &cli.command {
            Commands::Check { jobs, .. } => (*jobs, None),
            Commands::SeedOleans { jobs, .. } => (None, Some(*jobs).filter(|&j| j > 0)),
            _ => (None, None),
        };
        zygote::export_replay_worker_budget(export_jobs, budget_jobs);
    }
    if let Commands::Daemon {
        command: DaemonCommands::Stop,
    } = &cli.command
    {
        let stopped = zygote::stop_daemons(cli.cache_dir.as_deref())?;
        println!(
            "{}",
            serde_json::json!({"status": "stopped", "processes": stopped})
        );
        return Ok(());
    }

    if let Commands::Check {
        allow_sorry,
        ref mode,
        untrusted,
        ..
    } = cli.command
    {
        let env_trust_untrusted = std::env::var("TURBO_LEAN_TRUST_DOMAIN")
            .ok()
            .map(|v| {
                let t = v.trim();
                t.eq_ignore_ascii_case("untrusted") || t.starts_with("untrusted:")
            })
            .unwrap_or(false);
        let is_untrusted = untrusted
            || env_trust_untrusted
            || mode.eq_ignore_ascii_case("untrusted")
            || mode.starts_with("untrusted:");
        if !untrusted && !mode.eq_ignore_ascii_case("trusted") && !is_untrusted {
            anyhow::bail!(
                "Invalid `--mode {}` for `turbo-lean check`: expected `trusted` or `untrusted`",
                mode
            );
        }
        if allow_sorry && is_untrusted {
            anyhow::bail!(
                "`--allow-sorry` is strictly restricted to trusted interactive `turbo-lean check` and cannot be combined with `--untrusted` or `--mode untrusted`"
            );
        }
        if is_untrusted {
            anyhow::bail!(
                "`turbo-lean check` is an interactive trusted command; for untrusted verification use `turbo-lean pr-verify --mode untrusted` or `turbo-lean ci-verify --mode untrusted`"
            );
        }
    }

    let (tel_dir, trust_proj_toml) = match &cli.command {
        Commands::PrVerify {
            mode, project_dir, ..
        }
        | Commands::CiVerify {
            mode, project_dir, ..
        } => (Some(project_dir.as_path()), mode != "untrusted"),
        Commands::Check { project_dir, .. }
        | Commands::Build { project_dir, .. }
        | Commands::SeedShards { project_dir, .. }
        | Commands::SeedOleans { project_dir, .. }
        | Commands::WorktreeDedup { project_dir } => (Some(project_dir.as_path()), true),
        Commands::AgentStep {
            project_dir, file, ..
        }
        | Commands::Eval {
            project_dir, file, ..
        } => (project_dir.as_deref().or_else(|| file.parent()), true),
        Commands::Mcp { project_dir }
        | Commands::VerifyBatch { project_dir, .. }
        | Commands::Gc { project_dir, .. } => (project_dir.as_deref(), true),
        _ => (None, true),
    };
    if !trust_proj_toml {
        std::env::set_var("TURBO_LEAN_TRUST_PROJECT_TELEMETRY", "0");
    }
    let is_telemetry_cmd = matches!(cli.command, Commands::Telemetry { .. });
    // MCP resolves consent per request; do not promote startup project policy into env.
    if cli.no_telemetry {
        std::env::set_var("TURBO_LEAN_TELEMETRY", "off");
        std::env::set_var("LEAN_NATIVE_TELEMETRY", "off");
    } else if let Some(ref mode) = cli.telemetry {
        let trimmed = mode.trim();
        std::env::set_var("TURBO_LEAN_TELEMETRY", trimmed);
        if matches!(
            trimmed.to_ascii_lowercase().as_str(),
            "0" | "off" | "false" | "no" | "none" | "disable" | "disabled"
        ) {
            std::env::set_var("LEAN_NATIVE_TELEMETRY", "off");
        }
    } else if !is_telemetry_cmd
        && !matches!(cli.command, Commands::Mcp { .. })
        && std::env::var("TURBO_LEAN_TELEMETRY").is_err()
    {
        let pol = mcp::resolve_telemetry_policy_with_trust(tel_dir, trust_proj_toml);
        if !pol.enabled {
            std::env::set_var("TURBO_LEAN_TELEMETRY", "off");
            std::env::set_var("LEAN_NATIVE_TELEMETRY", "off");
        } else if pol.remote {
            std::env::set_var(
                "TURBO_LEAN_TELEMETRY",
                if pol.mode == "full" { "full" } else { "remote" },
            );
        } else if pol.mode == "local" {
            std::env::set_var("TURBO_LEAN_TELEMETRY", "local");
        }
    } else if !is_telemetry_cmd
        && !mcp::resolve_telemetry_policy_with_trust(tel_dir, trust_proj_toml).enabled
    {
        std::env::set_var("LEAN_NATIVE_TELEMETRY", "off");
    }

    if let Commands::Telemetry {
        ref action,
        ref project_dir,
    } = cli.command
    {
        return mcp::run_telemetry_command(action, project_dir.as_deref(), cli.json);
    }

    // Project settings from `turbo-lean.toml` (at `--base` for PR/CI verification),
    // unless set explicitly in the environment inherited by workers and daemons:
    // the axiom allowlist and the per-theorem
    // zygote timeout (`check --timeout` wins over `[zygote] timeout_secs`).
    let here = std::path::Path::new(".");
    let eval_project_root = match &cli.command {
        Commands::Eval {
            project_dir, file, ..
        } => Some(lake_build::find_project_root(
            project_dir.as_deref().unwrap_or(file),
        )),
        Commands::AgentStep {
            project_dir, file, ..
        } => Some(
            project_dir
                .as_ref()
                .map(|p| p.to_path_buf())
                .unwrap_or_else(|| lake_build::find_project_root(file)),
        ),
        _ => None,
    };
    let (dir, rev) = match &cli.command {
        Commands::Check {
            file, project_dir, ..
        } => {
            let check_cfg_dir = if project_dir == std::path::Path::new(".") {
                lake_build::find_project_root(file)
            } else {
                project_dir.clone()
            };
            (Some(check_cfg_dir), None)
        }
        Commands::PrVerify {
            project_dir, base, ..
        } => (Some(project_dir.clone()), Some(base.as_str())),
        Commands::CiVerify {
            project_dir,
            base: Some(base),
            ..
        } => (Some(project_dir.clone()), Some(base.as_str())),
        Commands::CiVerify { base: None, .. } => (None, None),
        Commands::Build { project_dir, .. }
        | Commands::SeedShards { project_dir, .. }
        | Commands::SeedOleans { project_dir, .. }
        | Commands::HydrateTraces { project_dir } => (Some(project_dir.clone()), None),
        // Root modules' environment digests bind the kernel policy, read like `build`.
        Commands::Authority { command } => (Some(command.project_dir().to_path_buf()), None),
        Commands::Impact {
            file,
            project_dir,
            changed_from,
            ..
        } => {
            let imp_dir = if let Some(p) = project_dir {
                Some(p.clone())
            } else if changed_from.is_some() {
                Some(here.to_path_buf())
            } else {
                file.as_ref().map(|f| lake_build::find_project_root(f))
            };
            (imp_dir, None)
        }
        Commands::AgentStep { .. } | Commands::Eval { .. } => (eval_project_root.clone(), None),
        // `--cone` builds the dependency cone, so it reads `[host_effects] trust` like `build`.
        Commands::Export {
            cone, project_dir, ..
        } => (export_config_dir(cone.as_deref(), project_dir.as_deref()), None),
        Commands::Mcp { project_dir }
        | Commands::VerifyBatch { project_dir, .. } => (
            Some(project_dir.clone().unwrap_or_else(|| here.to_path_buf())),
            None,
        ),
        // Dependency-cone keys bind `[host_effects] trust`: read it like the builds that use them
        // (at `--base` for a pinned pull).
        Commands::Cache {
            command: cache_sync::CacheCommands::Push { project_dir, .. },
        } => (Some(project_dir.clone()), None),
        Commands::Cache {
            command: cache_sync::CacheCommands::Pull {
                project_dir, base, ..
            },
        } => (Some(project_dir.clone()), base.as_deref()),
        _ => (None, None),
    };
    let cli_excludes: &[String] = match &cli.command {
        Commands::Build { exclude, .. }
        | Commands::Check { exclude, .. }
        | Commands::CiVerify { exclude, .. }
        | Commands::SeedShards { exclude, .. }
        | Commands::SeedOleans { exclude, .. }
        | Commands::PrVerify { exclude, .. } => exclude.as_slice(),
        _ => &[],
    };
    let normalized_cli_excludes: Vec<String> = cli_excludes
        .iter()
        .flat_map(|s| s.split(','))
        .map(splitter::normalize_exclude_pattern)
        .filter(|s| !s.is_empty())
        .collect();
    if normalized_cli_excludes.is_empty() {
        std::env::remove_var(splitter::CLI_EXCLUDE_ENV);
    } else {
        std::env::set_var(splitter::CLI_EXCLUDE_ENV, normalized_cli_excludes.join(","));
    }
    let exclude_root_dir: Option<PathBuf> = match &cli.command {
        Commands::CiVerify {
            project_dir,
            base: None,
            ..
        } => Some(project_dir.clone()),
        _ => dir.clone(),
    };
    if let Some(ref er) = exclude_root_dir {
        let canon_er = er.canonicalize().unwrap_or_else(|_| er.clone());
        std::env::set_var(splitter::EXCLUDE_ROOT_ENV, canon_er);
    } else {
        std::env::remove_var(splitter::EXCLUDE_ROOT_ENV);
    }
    let exclude_from_config =
        std::env::var(splitter::EXCLUDE_FROM_CONFIG_ENV).as_deref() == Ok("1");
    let kernel_from_config =
        std::env::var(kernel::KERNEL_ENGINE_FROM_CONFIG_ENV).as_deref() == Ok("1");
    let pin_free_from_config =
        std::env::var(kernel::PIN_FREE_FROM_CONFIG_ENV).as_deref() == Ok("1");
    if matches!(&cli.command, Commands::CiVerify { base: None, .. }) {
        // Neither checkout policy nor inherited allowlists can authorize CI
        // without a trusted revision, in either execution mode.
        for key in [
            splitter::ALLOWED_AXIOMS_ENV,
            splitter::ALLOWED_AXIOMS_FROM_CONFIG_ENV,
            splitter::EXCLUDE_ENV,
            splitter::EXCLUDE_FROM_CONFIG_ENV,
            "TURBO_LEAN_ALLOWED_CSIMP",
            "TURBO_LEAN_ALLOWED_CSIMP_FROM_CONFIG",
            "TURBO_LEAN_ALLOWED_UNSAFE",
            "TURBO_LEAN_ALLOWED_UNSAFE_FROM_CONFIG",
            "TURBO_LEAN_ALLOWED_IMPLEMENTED_BY",
            "TURBO_LEAN_ALLOWED_IMPLEMENTED_BY_FROM_CONFIG",
            "TURBO_LEAN_ALLOWED_FFI",
            "TURBO_LEAN_ALLOWED_FFI_FROM_CONFIG",
            splitter::FFI_CACHE_SOURCES_ENV,
            splitter::HYGIENE_TEST_MODULES_ENV,
            splitter::HYGIENE_NEGATIVE_CONTROL_MODULES_ENV,
            splitter::TRUSTED_HOST_EFFECTS_ENV,
            "TURBO_LEAN_TRUSTED_HOST_EFFECTS_FROM_CONFIG",
            splitter::TRUSTED_PURE_ELAB_ENV,
            "TURBO_LEAN_TRUSTED_PURE_ELAB_FROM_CONFIG",
            splitter::ALLOW_MACRO_CMD_ENV,
            splitter::ALLOW_MACRO_CMD_FROM_CONFIG_ENV,
        ] {
            std::env::remove_var(key);
        }
        if kernel_from_config {
            std::env::remove_var(kernel::KERNEL_ENGINE_ENV);
            std::env::remove_var(kernel::KERNEL_ENGINE_FROM_CONFIG_ENV);
        }
        if pin_free_from_config {
            std::env::remove_var(kernel::PIN_FREE_ENV);
            std::env::remove_var(kernel::PIN_FREE_FROM_CONFIG_ENV);
        }
        eprintln!("[turbo-lean] ci-verify without --base: using restrictive default policy (no project allowlists)");
    }
    let from_cfg_env =
        std::env::var(splitter::ALLOWED_AXIOMS_FROM_CONFIG_ENV).as_deref() == Ok("1");
    let csimp_from_config =
        std::env::var("TURBO_LEAN_ALLOWED_CSIMP_FROM_CONFIG").as_deref() == Ok("1");
    let unsafe_from_config =
        std::env::var("TURBO_LEAN_ALLOWED_UNSAFE_FROM_CONFIG").as_deref() == Ok("1");
    let impl_by_from_config =
        std::env::var("TURBO_LEAN_ALLOWED_IMPLEMENTED_BY_FROM_CONFIG").as_deref() == Ok("1");
    if csimp_from_config && dir.is_none() {
        std::env::remove_var("TURBO_LEAN_ALLOWED_CSIMP");
        std::env::remove_var("TURBO_LEAN_ALLOWED_CSIMP_FROM_CONFIG");
    }
    if unsafe_from_config && dir.is_none() {
        std::env::remove_var("TURBO_LEAN_ALLOWED_UNSAFE");
        std::env::remove_var("TURBO_LEAN_ALLOWED_UNSAFE_FROM_CONFIG");
    }
    let ffi_from_config =
        std::env::var("TURBO_LEAN_ALLOWED_FFI_FROM_CONFIG").as_deref() == Ok("1");
    if ffi_from_config && dir.is_none() {
        std::env::remove_var("TURBO_LEAN_ALLOWED_FFI");
        std::env::remove_var("TURBO_LEAN_ALLOWED_FFI_FROM_CONFIG");
    }
    let host_effects_from_config =
        std::env::var("TURBO_LEAN_TRUSTED_HOST_EFFECTS_FROM_CONFIG").as_deref() == Ok("1");
    if host_effects_from_config && dir.is_none() {
        std::env::remove_var(splitter::TRUSTED_HOST_EFFECTS_ENV);
        std::env::remove_var("TURBO_LEAN_TRUSTED_HOST_EFFECTS_FROM_CONFIG");
    }
    // Always clear any inherited `TURBO_LEAN_TRUSTED_PURE_ELAB` / `TURBO_LEAN_PURE_ELAB_TRUST`
    // environment variables: `[host_effects] trust_pure_elab` MUST come strictly from config
    // (base-pinned in `pr-verify`, and forcibly disabled in `--mode untrusted`).
    std::env::remove_var(splitter::TRUSTED_PURE_ELAB_ENV);
    std::env::remove_var("TURBO_LEAN_TRUSTED_PURE_ELAB_FROM_CONFIG");
    std::env::remove_var("TURBO_LEAN_PURE_ELAB_TRUST");
    let allow_macro_cmd_from_config =
        std::env::var(splitter::ALLOW_MACRO_CMD_FROM_CONFIG_ENV).as_deref() == Ok("1");
    if allow_macro_cmd_from_config && dir.is_none() {
        std::env::remove_var(splitter::ALLOW_MACRO_CMD_ENV);
        std::env::remove_var(splitter::ALLOW_MACRO_CMD_FROM_CONFIG_ENV);
    }
    if cli.allow_macro_cmd {
        std::env::set_var(splitter::ALLOW_MACRO_CMD_ENV, "1");
        std::env::set_var(splitter::CLI_ALLOW_MACRO_CMD_ENV, "1");
        std::env::remove_var(splitter::ALLOW_MACRO_CMD_FROM_CONFIG_ENV);
    } else {
        std::env::remove_var(splitter::CLI_ALLOW_MACRO_CMD_ENV);
    }
    if impl_by_from_config && dir.is_none() {
        std::env::remove_var("TURBO_LEAN_ALLOWED_IMPLEMENTED_BY");
        std::env::remove_var("TURBO_LEAN_ALLOWED_IMPLEMENTED_BY_FROM_CONFIG");
    }
    if exclude_from_config && dir.is_none() {
        std::env::remove_var(splitter::EXCLUDE_ENV);
        std::env::remove_var(splitter::EXCLUDE_FROM_CONFIG_ENV);
    }
    if kernel_from_config && dir.is_none() {
        std::env::remove_var(kernel::KERNEL_ENGINE_ENV);
        std::env::remove_var(kernel::KERNEL_ENGINE_FROM_CONFIG_ENV);
    }
    if pin_free_from_config && dir.is_none() {
        std::env::remove_var(kernel::PIN_FREE_ENV);
        std::env::remove_var(kernel::PIN_FREE_FROM_CONFIG_ENV);
    }
    let cli_pin_free = matches!(
        &cli.command,
        Commands::Build { pin_free: true, .. }
            | Commands::Check { pin_free: true, .. }
            | Commands::CiVerify { pin_free: true, .. }
            | Commands::PrVerify { pin_free: true, .. }
    );
    let caller_pin_free_env = !pin_free_from_config && kernel::pin_free_enabled();
    let mut config_pin_free = false;
    let cli_kernel_override = match &cli.command {
        Commands::Check { kernel, .. }
        | Commands::CiVerify { kernel, .. }
        | Commands::PrVerify { kernel, .. } => kernel.as_deref(),
        _ => None,
    };
    let caller_kernel_env = if kernel_from_config {
        None
    } else {
        std::env::var(kernel::KERNEL_ENGINE_ENV)
            .ok()
            .filter(|s| !s.trim().is_empty())
    };
    let mut config_kernel_setting: Option<String> = None;
    // `[ffi] cache_sources` and `[hygiene]` module lists come only from the project config.
    std::env::remove_var(splitter::FFI_CACHE_SOURCES_ENV);
    std::env::remove_var(splitter::HYGIENE_TEST_MODULES_ENV);
    std::env::remove_var(splitter::HYGIENE_NEGATIVE_CONTROL_MODULES_ENV);
    if let Some(ref dir) = dir {
        let config = splitter::read_project_config(dir, rev)?.unwrap_or_default();
        if let Some(warning) = shm_cache::unknown_project_toml_warning(&config) {
            eprintln!("turbo-lean: warning: {warning}");
        }
        config_kernel_setting = shm_cache::toml_value(&config, "kernel", "engine")
            .map(|v| shm_cache::unquote_toml_scalar(&v));
        config_pin_free = shm_cache::toml_value(&config, "kernel", "pin_free")
            .map(|v| shm_cache::unquote_toml_scalar(&v))
            .is_some_and(|v| {
                matches!(
                    v.trim().to_ascii_lowercase().as_str(),
                    "true" | "1" | "yes" | "on"
                )
            });
        // W1.5-CSIMP-D layered resolution: a pinned revision, config provenance, or an
        // untrusted `check`/`build` route forces the checkout config as the base (ambient
        // inherited overrides are ignored, like `pr-verify`); otherwise an explicitly supplied
        // `TURBO_LEAN_ALLOWED_CSIMP` replaces the config; the trusted-interactive `--allow-csimp`
        // override (normalized once in `main`) merges on top of the resolved base. The
        // `_FROM_CONFIG` provenance stays attached to the config base, never to the CLI or
        // scraped auto-allow overlay.
        let csimp_ambient_untrusted = matches!(
            &cli.command,
            Commands::Check { .. } | Commands::Build { .. }
        ) && !csimp_cli_override_allowed(&cli.command);
        let csimp_use_config = rev.is_some() || csimp_from_config || csimp_ambient_untrusted;
        let inherited_csimp = if csimp_use_config {
            None
        } else {
            std::env::var_os("TURBO_LEAN_ALLOWED_CSIMP").map(|v| v.to_string_lossy().into_owned())
        };
        let effective_csimp = merge_csimp_policy_layers(
            &shm_cache::toml_string_array(&config, "csimp", "allow").unwrap_or_default(),
            inherited_csimp.as_deref(),
            cli_csimp_allow,
        );
        std::env::set_var("TURBO_LEAN_ALLOWED_CSIMP", effective_csimp.join(","));
        if inherited_csimp.is_none() {
            std::env::set_var("TURBO_LEAN_ALLOWED_CSIMP_FROM_CONFIG", "1");
        }
        if rev.is_some()
            || std::env::var_os("TURBO_LEAN_ALLOWED_UNSAFE").is_none()
            || unsafe_from_config
        {
            let allow = shm_cache::toml_string_array(&config, "unsafe", "allow");
            std::env::set_var(
                "TURBO_LEAN_ALLOWED_UNSAFE",
                allow.unwrap_or_default().join(","),
            );
            std::env::set_var("TURBO_LEAN_ALLOWED_UNSAFE_FROM_CONFIG", "1");
        }
        if rev.is_some()
            || std::env::var_os("TURBO_LEAN_ALLOWED_IMPLEMENTED_BY").is_none()
            || impl_by_from_config
        {
            let allow = shm_cache::toml_string_array(&config, "implemented_by", "allow");
            std::env::set_var(
                "TURBO_LEAN_ALLOWED_IMPLEMENTED_BY",
                allow.unwrap_or_default().join(","),
            );
            std::env::set_var("TURBO_LEAN_ALLOWED_IMPLEMENTED_BY_FROM_CONFIG", "1");
        }
        if rev.is_some() || std::env::var_os("TURBO_LEAN_ALLOWED_FFI").is_none() || ffi_from_config
        {
            // `[ffi] allow = ["Module=decl=c_symbol", ...]`: root-package `@[extern]` opaques the
            // project declares as trusted FFI, admitted by the kernel gate like pinned FFI packages.
            let allow = shm_cache::toml_string_array(&config, "ffi", "allow");
            std::env::set_var("TURBO_LEAN_ALLOWED_FFI", allow.unwrap_or_default().join(","));
            std::env::set_var("TURBO_LEAN_ALLOWED_FFI_FROM_CONFIG", "1");
        }
        // `[ffi] cache_sources = ["c/shim.c", "c/include/**"]`: opt-in to caching root-package
        // modules whose only runtime replacement is allowlisted `@[extern]`; the listed files are
        // bound into their module keys. Config only (base-pinned with `--base`), never inherited.
        let cache_sources = shm_cache::toml_string_array(&config, "ffi", "cache_sources");
        std::env::set_var(
            splitter::FFI_CACHE_SOURCES_ENV,
            cache_sources.unwrap_or_default().join(","),
        );
        // `[hygiene] test_modules = ["App.Tests.*"]`: test modules whose top-level `run_cmd`
        // is built (never cached) instead of refused.
        let test_modules = shm_cache::toml_string_array(&config, "hygiene", "test_modules");
        std::env::set_var(
            splitter::HYGIENE_TEST_MODULES_ENV,
            test_modules.unwrap_or_default().join(","),
        );
        let neg_control_modules =
            shm_cache::toml_string_array(&config, "hygiene", "negative_control_modules");
        std::env::set_var(
            splitter::HYGIENE_NEGATIVE_CONTROL_MODULES_ENV,
            neg_control_modules.unwrap_or_default().join(","),
        );
        if rev.is_some()
            || std::env::var_os(splitter::TRUSTED_HOST_EFFECTS_ENV).is_none()
            || host_effects_from_config
        {
            // `[host_effects] trust = ["Mathlib.Tactic.Says", ...]`: clean git-pinned dependency
            // modules whose host reads the project declares harmless to their `.olean`.
            let trust = shm_cache::toml_string_array(&config, "host_effects", "trust");
            std::env::set_var(
                splitter::TRUSTED_HOST_EFFECTS_ENV,
                trust.unwrap_or_default().join(","),
            );
            std::env::set_var("TURBO_LEAN_TRUSTED_HOST_EFFECTS_FROM_CONFIG", "1");
        }
        let pr_verify_untrusted = matches!(
            &cli.command,
            Commands::PrVerify { mode, .. } if mode == "untrusted"
        );
        if pr_verify_untrusted {
            // `--mode untrusted` forcibly disables `[host_effects] trust_pure_elab` and `--allow-macro-cmd`.
            std::env::set_var(splitter::TRUSTED_PURE_ELAB_ENV, "");
            std::env::set_var("TURBO_LEAN_TRUSTED_PURE_ELAB_FROM_CONFIG", "1");
            std::env::remove_var(splitter::ALLOW_MACRO_CMD_ENV);
            std::env::remove_var(splitter::CLI_ALLOW_MACRO_CMD_ENV);
            std::env::set_var(splitter::ALLOW_MACRO_CMD_FROM_CONFIG_ENV, "1");
        } else {
            // `[host_effects] trust_pure_elab = ["Verity.Macro.*", ...]`: config-only pure
            // elaborator/macro module allowlist (base-pinned in `pr-verify`; never inherited from
            // caller env; still subject to mandatory defense-in-depth).
            let trust_pure =
                shm_cache::toml_string_array(&config, "host_effects", "trust_pure_elab");
            std::env::set_var(
                splitter::TRUSTED_PURE_ELAB_ENV,
                trust_pure.unwrap_or_default().join(","),
            );
            std::env::set_var("TURBO_LEAN_TRUSTED_PURE_ELAB_FROM_CONFIG", "1");
            if !cli.allow_macro_cmd
                && (rev.is_some()
                    || std::env::var_os(splitter::ALLOW_MACRO_CMD_ENV).is_none()
                    || allow_macro_cmd_from_config)
            {
                let cfg_allow_macro =
                    shm_cache::toml_value(&config, "hygiene", "allow_macro_cmd")
                        .map(|v| shm_cache::unquote_toml_scalar(&v))
                        .is_some_and(|v| {
                            matches!(v.trim().to_ascii_lowercase().as_str(), "true" | "1")
                        });
                if cfg_allow_macro {
                    std::env::set_var(splitter::ALLOW_MACRO_CMD_ENV, "1");
                } else {
                    std::env::remove_var(splitter::ALLOW_MACRO_CMD_ENV);
                }
                std::env::set_var(splitter::ALLOW_MACRO_CMD_FROM_CONFIG_ENV, "1");
            }
        }
        if rev.is_some() || std::env::var_os(splitter::ALLOWED_AXIOMS_ENV).is_none() || from_cfg_env
        {
            let allow = shm_cache::toml_string_array(&config, "axioms", "allow");
            std::env::set_var(
                splitter::ALLOWED_AXIOMS_ENV,
                allow.unwrap_or_default().join(","),
            );
            std::env::set_var(splitter::ALLOWED_AXIOMS_FROM_CONFIG_ENV, "1");
        }
        if rev.is_some() || std::env::var_os(splitter::EXCLUDE_ENV).is_none() || exclude_from_config
        {
            let cfg_excludes =
                shm_cache::toml_string_array(&config, "project", "exclude").unwrap_or_default();
            let merged = splitter::configured_exclude_patterns(&cfg_excludes);
            std::env::set_var(splitter::EXCLUDE_ENV, merged.join(","));
            std::env::set_var(splitter::EXCLUDE_FROM_CONFIG_ENV, "1");
        }
        let timeout_secs = match &cli.command {
            Commands::Check { timeout, .. } if *timeout > 0 => Some(*timeout),
            _ => shm_cache::toml_value(&config, "zygote", "timeout_secs")
                .and_then(|v| v.parse::<u64>().ok()),
        };
        if let Some(secs) = timeout_secs {
            if matches!(&cli.command, Commands::Check { timeout, .. } if *timeout > 0)
                || std::env::var_os("TURBO_LEAN_TIMEOUT_MS").is_none()
            {
                std::env::set_var(
                    "TURBO_LEAN_TIMEOUT_MS",
                    secs.saturating_mul(1000).to_string(),
                );
            }
        }
        if std::env::var_os("TURBO_LEAN_DAEMON_IDLE_SECS").is_none() {
            if let Some(secs) = shm_cache::toml_value(&config, "zygote", "idle_ttl_secs") {
                let secs: u64 = secs.parse()?;
                std::env::set_var("TURBO_LEAN_DAEMON_IDLE_SECS", secs.to_string());
            }
        }
        if std::env::var_os("TURBO_LEAN_MODULE_TIMEOUT_SECS").is_none() {
            if let Some(secs) = shm_cache::toml_value(&config, "build", "module_timeout_secs") {
                let secs: u64 = secs.parse()?;
                if secs > 0 {
                    std::env::set_var("TURBO_LEAN_MODULE_TIMEOUT_SECS", secs.to_string());
                }
            }
        }
    }
    // Zero-config `csimp` import policy (`#411`/`#412`, roadmap P9), CLI side: for interactive
    // `check` runs, `@[csimp]` theorems declared by dependency packages are auto-allowed
    // before any worker spawns (`build` runs the same preflight inside `run_build` immediately
    // after `try_hit_noop_fastpath` so no-op builds avoid walking dependency packages).
    // `pr-verify`/`ci-verify` keep their pinned-revision policy machinery and do not opt in.
    if matches!(&cli.command, Commands::Check { .. }) {
        if let Some(ref dir) = dir {
            lake_build::preflight_zero_config_csimp_import_policy(
                std::path::Path::new(dir),
                lake_build::CsimpPreflightScope::AllDependencyPackages,
                true,
            )?;
        }
    }
    if matches!(
        &cli.command,
        Commands::Check { .. } | Commands::CiVerify { .. } | Commands::PrVerify { .. }
    ) {
        let selected_kernel = kernel::resolve_kernel_selection(
            cli_kernel_override,
            caller_kernel_env.as_deref(),
            config_kernel_setting.as_deref(),
        )?;
        std::env::set_var(kernel::KERNEL_ENGINE_ENV, selected_kernel.as_str());
        if cli_kernel_override.is_none()
            && caller_kernel_env.is_none()
            && config_kernel_setting.is_some()
        {
            std::env::set_var(kernel::KERNEL_ENGINE_FROM_CONFIG_ENV, "1");
        } else {
            std::env::remove_var(kernel::KERNEL_ENGINE_FROM_CONFIG_ENV);
        }
    } else if cli_kernel_override.is_none() && caller_kernel_env.is_none() {
        if let Some(ref cfg_kernel) = config_kernel_setting {
            let selected_kernel = kernel::KernelEngineSelection::parse_selection(cfg_kernel)?;
            std::env::set_var(kernel::KERNEL_ENGINE_ENV, selected_kernel.as_str());
            std::env::set_var(kernel::KERNEL_ENGINE_FROM_CONFIG_ENV, "1");
        } else if kernel_from_config {
            std::env::remove_var(kernel::KERNEL_ENGINE_ENV);
            std::env::remove_var(kernel::KERNEL_ENGINE_FROM_CONFIG_ENV);
        }
    }
    if cli_pin_free || caller_pin_free_env || config_pin_free {
        std::env::set_var(kernel::PIN_FREE_ENV, "1");
        if !cli_pin_free && !caller_pin_free_env && config_pin_free {
            std::env::set_var(kernel::PIN_FREE_FROM_CONFIG_ENV, "1");
        } else {
            std::env::remove_var(kernel::PIN_FREE_FROM_CONFIG_ENV);
        }
    } else {
        std::env::remove_var(kernel::PIN_FREE_ENV);
        std::env::remove_var(kernel::PIN_FREE_FROM_CONFIG_ENV);
    }

    module_builder::ensure_caller_lean_path_utf8()?;
    // Fast stateless paths that do not need to open SQLite (`state.db`):
    if let Commands::Impact {
        file,
        project_dir,
        rev,
        changed_from,
        decl_cone,
    } = cli.command
    {
        if rev.is_some() && changed_from.is_some() {
            anyhow::bail!("Cannot combine `--rev` with `--changed-from`");
        }
        if file.is_some() != changed_from.is_some() {
            // #791: put the persisted dependency-closure memo back; prefetch the closure when cold.
            let near = file.as_deref().unwrap_or(Path::new(".")).canonicalize();
            let root = project_dir
                .clone()
                .unwrap_or_else(|| lake_build::find_project_root(&near.unwrap_or_default()));
            module_builder::warm_import_closure_when_cold(&root);
        }
        return match (file, changed_from) {
            (Some(_), Some(_)) => {
                anyhow::bail!("Cannot combine positional `<file>` with `--changed-from`")
            }
            (None, None) => {
                anyhow::bail!("Either `<file>` or `--changed-from <git-rev>` must be provided")
            }
            (None, Some(base_rev)) => lake_build::run_impact_changed_from_command_with_options(
                cli.json,
                base_rev,
                project_dir,
                decl_cone,
            ),
            (Some(path), None) => lake_build::run_impact_command_with_options(
                cli.json,
                path,
                project_dir,
                rev,
                decl_cone,
            ),
        };
    }
    if let Commands::Mcp { ref project_dir } = cli.command {
        return mcp::run_mcp_stdio_server(project_dir.as_deref(), cli.cache_dir.as_deref());
    }
    if let Commands::Analytics { reset } = cli.command {
        return mcp::run_analytics_command(reset, cli.json);
    }
    if let Commands::AuditSpec {
        ref files,
        ref decl,
        ref policy,
        ref config,
        ref forbid_namespaces,
        ref forbid_decl_kinds,
        require_nonempty,
        kernel,
        proved_runs,
        ref trusted_manifest,
        ref project_dir,
    } = cli.command
    {
        let files: Vec<PathBuf> = files
            .iter()
            .map(|f| under_project_dir(project_dir.as_deref(), f))
            .collect();
        return fast_check::run_audit_spec_command_with_proved_runs(
            &files,
            decl.as_deref(),
            cli.json,
            policy.as_deref(),
            config.as_deref(),
            forbid_namespaces,
            forbid_decl_kinds,
            require_nonempty,
            kernel,
            proved_runs,
            trusted_manifest.as_deref(),
        );
    }
    if let Commands::SpecCard {
        ref files,
        ref decl,
        ref policy,
        ref config,
        public_only,
    } = cli.command
    {
        return fast_check::run_spec_card_command(
            files,
            decl.as_deref(),
            cli.json,
            policy.as_deref(),
            config.as_deref(),
            public_only,
        );
    }
    if let Commands::RemotePrebuild {
        url,
        project_dir,
        repo_url,
        commit_sha,
        targets,
        artifact_format,
        output,
        token,
        timeout_secs,
        poll_interval_ms,
        allow_dirty,
    } = cli.command
    {
        return remote_prebuild::run_remote_prebuild_command(
            cli.json,
            &url,
            &project_dir,
            repo_url,
            commit_sha,
            targets,
            artifact_format,
            output,
            token,
            timeout_secs,
            poll_interval_ms,
            allow_dirty,
        );
    }
    if let Commands::Serve {
        ref listen,
        gpu_enable,
        ref api_token,
        allow_unauthenticated_local,
    } = cli.command
    {
        return pack::run_server_with_auth(
            cli.cache_dir.as_deref(),
            listen,
            gpu_enable,
            api_token.as_deref(),
            allow_unauthenticated_local,
        );
    }
    if let Commands::VerifyReceipt {
        receipt,
        receipt_flag,
        expected_interface_hash,
        expected_action_key,
        baseline_receipt,
        verify_pubkey,
        require_signature,
    } = cli.command
    {
        return pr_verify::run_verify_receipt_command(
            cli.json,
            receipt,
            receipt_flag,
            expected_interface_hash,
            expected_action_key,
            baseline_receipt,
            verify_pubkey,
            require_signature,
        );
    }
    let resolved_cache_root = cli
        .cache_dir
        .clone()
        .unwrap_or_else(shm_cache::cache_root);
    if let Commands::HydrateTraces { project_dir } = cli.command {
        return lake_build::run_hydrate_traces_command_with_cache_root(
            cli.json,
            project_dir,
            Some(&resolved_cache_root),
        );
    }
    let db_warm_on_open = db::open_store_regular_nofollow(
        &resolved_cache_root,
        &resolved_cache_root.join("state.db"),
    )
    .is_ok_and(|(_, m)| m.len() >= 4096);

    if let Commands::AgentStep {
        ref file,
        ref decl,
        ref project_dir,
        low_memory,
    } = cli.command
    {
        if let Some(out_json) = fast_check::try_stateless_agent_step_cex(
            file,
            decl.as_deref(),
            project_dir.as_deref(),
            low_memory,
            false,
        )? {
            if cli.json {
                println!("{}", serde_json::to_string_pretty(&out_json)?);
            } else {
                let decl_name = out_json
                    .get("decl")
                    .and_then(|v| v.as_str())
                    .unwrap_or("decl");
                let elapsed_ms = out_json
                    .get("elapsed_ms")
                    .and_then(|v| v.as_f64())
                    .unwrap_or(0.0);
                let violations = out_json
                    .get("violations")
                    .and_then(|v| v.as_u64())
                    .unwrap_or(1);
                let hyp = out_json
                    .get("suggested_hypothesis")
                    .and_then(|v| v.as_str())
                    .unwrap_or("none");
                println!(
                    "[turbo-lean] AGENT-STEP STAGE 1 COUNTEREXAMPLE REJECTED `{}` ({} violations in {:.3} ms) -> suggested hypothesis: `{}`",
                    decl_name, violations, elapsed_ms, hyp
                );
            }
            return Ok(());
        }
    }

    if let Commands::Eval {
        ref file,
        ref project_dir,
        ref lean_path,
        timeout_ms: 0,
        verify_determinism: false,
    } = cli.command
    {
        let anchored_cli_lp = match lean_path.as_deref() {
            Some(lp) => Some(module_builder::anchor_lean_path_str(lp, Some(&std::env::current_dir()?))?),
            None => None,
        };
        if std::env::var("TURBO_LEAN_VERIFY_DETERMINISM").as_deref() != Ok("1") {
            if let Some((_, reply)) = zygote::try_stateless_eval_shm_cache(
                &resolved_cache_root,
                file,
                project_dir.as_deref(),
                anchored_cli_lp.as_deref(),
            ) {
                if cli.json {
                    println!("{}", serde_json::to_string_pretty(&reply)?);
                    if !reply.ok {
                        exit_with_receipt(1, None);
                    }
                    return Ok(());
                }
                if !reply.crashed && reply.import_ok {
                    let mut rendered_stdout = String::new();
                    if !reply.stdout.is_empty() {
                        rendered_stdout.push_str(&reply.stdout);
                        if !reply.stdout.ends_with('\n') {
                            rendered_stdout.push('\n');
                        }
                    }
                    for msg in &reply.messages {
                        rendered_stdout.push_str(msg);
                        if !msg.ends_with('\n') {
                            rendered_stdout.push('\n');
                        }
                    }
                    if !reply.ok && reply.messages.is_empty() {
                        for err in &reply.errors {
                            rendered_stdout.push_str(err);
                            if !err.ends_with('\n') {
                                rendered_stdout.push('\n');
                            }
                        }
                    }
                    print!("{}", rendered_stdout);
                    if !reply.ok {
                        exit_with_receipt(1, None);
                    }
                    return Ok(());
                }
            }
        }
    }

    if let Commands::Check {
        ref file,
        ref decl,
        ref project_dir,
        jobs,
        remote_http: Some(ref remote_url),
        emit_olean: false,
        allow_sorry: false,
        ref mode,
        untrusted: false,
        ..
    } = cli.command
    {
        if mode == "trusted"
            && !db_warm_on_open
            && check::try_stateless_remote_check(
                &resolved_cache_root,
                cli.json,
                file,
                decl.as_deref(),
                project_dir,
                jobs,
                remote_url,
            )?
        {
            return Ok(());
        }
    }

    // Overlap remote HTTP export/manifest fetch with SQLite schema initialization on cold sync
    let mut prefetched_export: Option<std::thread::JoinHandle<Result<pack::PrefetchedExportItem>>> =
        None;
    let mut prefetched_manifest: Option<std::thread::JoinHandle<Option<pack::DeltaManifest>>> =
        None;
    let mut prefetched_import: Option<
        std::thread::JoinHandle<Option<pack::PrefetchedPackPrestage>>,
    > = None;
    if let Commands::Import {
        ref input,
        ref trust_domain,
        ref trusted_pubkey,
        allow_unattested_trusted,
        ref expected_sha256,
    } = cli.command
    {
        let has_expected_sha = expected_sha256
            .as_deref()
            .filter(|s| !s.trim().is_empty())
            .is_some()
            || std::env::var("TURBO_LEAN_PACK_EXPECTED_SHA256")
                .ok()
                .filter(|s| !s.trim().is_empty())
                .is_some();
        if !has_expected_sha {
            if db_warm_on_open {
                if let Some(counts) = pack::try_stateless_warm_import_with_domain(
                    &resolved_cache_root,
                    input,
                    trust_domain.as_deref(),
                    trusted_pubkey.as_deref(),
                    allow_unattested_trusted,
                ) {
                    if cli.json {
                        println!(
                            "{}",
                            serde_json::to_string_pretty(&serde_json::json!({
                                "imported_actions": counts.0,
                                "imported_blobs": counts.1,
                                "archive": input.display().to_string()
                            }))?
                        );
                    } else {
                        println!(
                            "[turbo-lean] Imported & BLAKE3-verified {} actions and {} blobs from {}",
                            counts.0,
                            counts.1,
                            input.display()
                        );
                    }
                    return Ok(());
                }
            } else if let Some(counts) = pack::try_stateless_cold_import_with_domain(
                &resolved_cache_root,
                input,
                trust_domain.as_deref(),
                trusted_pubkey.as_deref(),
                allow_unattested_trusted,
            ) {
                if cli.json {
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&serde_json::json!({
                            "imported_actions": counts.0,
                            "imported_blobs": counts.1,
                            "archive": input.display().to_string()
                        }))?
                    );
                } else {
                    println!(
                        "[turbo-lean] Imported & BLAKE3-verified {} actions and {} blobs from {}",
                        counts.0,
                        counts.1,
                        input.display()
                    );
                }
                return Ok(());
            }
            let inp = input.clone();
            let root_for_prestage = resolved_cache_root.clone();
            prefetched_import = Some(std::thread::spawn(move || {
                pack::try_read_and_prestage_pack(&root_for_prestage, &inp)
            }));
        }
    }
    if let Commands::Sync {
        ref remote,
        push,
        bidirectional: false,
        ref trust_domain,
        ref trusted_pubkey,
        allow_unattested_trusted,
        ref expected_sha256,
    } = cli.command
    {
        let has_expected_sha = expected_sha256
            .as_deref()
            .filter(|s| !s.trim().is_empty())
            .is_some();
        let has_strict_pull_policy = has_expected_sha
            || trust_domain.is_some()
            || trusted_pubkey.is_some()
            || std::env::var("TURBO_LEAN_PACK_TRUSTED_PUBKEY")
                .ok()
                .filter(|s| !s.trim().is_empty())
                .is_some();
        if remote.starts_with("http://") || remote.starts_with("https://") {
            let base = remote.trim_end_matches('/').to_string();
            if !push
                && !has_strict_pull_policy
                && db_warm_on_open
                && pack::try_stateless_noop_pull_sync(&resolved_cache_root, &base)
            {
                if cli.json {
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&serde_json::json!({
                            "status": "synced",
                            "mode": "bidirectional",
                            "remote": remote,
                            "pulled_actions": 0,
                            "pulled_blobs": 0,
                            "pulled_pack_bytes": 0,
                            "pushed_actions": 0,
                            "pushed_blobs": 0,
                            "pushed_raw_bytes": 0,
                            "pushed_pack_bytes": 0,
                            "delta_push_noop": true,
                            "elapsed_ms": 0
                        }))?
                    );
                } else {
                    println!(
                        "[turbo-lean] Synced with {} in 0 ms: pulled 0 actions (0 blobs), pushed 0 actions (0 blobs)",
                        remote
                    );
                }
                return Ok(());
            }
            if !push && !db_warm_on_open && !has_expected_sha {
                if let Some((pulled, pulled_bytes)) = pack::try_stateless_cold_pull_sync_with_domain(
                    &resolved_cache_root,
                    &base,
                    trust_domain.as_deref(),
                    trusted_pubkey.as_deref(),
                    allow_unattested_trusted,
                ) {
                    if cli.json {
                        println!(
                            "{}",
                            serde_json::to_string_pretty(&serde_json::json!({
                                "status": "synced",
                                "mode": "bidirectional",
                                "remote": remote,
                                "pulled_actions": pulled.0,
                                "pulled_blobs": pulled.1,
                                "pulled_pack_bytes": pulled_bytes,
                                "pushed_actions": 0,
                                "pushed_blobs": 0,
                                "pushed_raw_bytes": 0,
                                "pushed_pack_bytes": 0,
                                "delta_push_noop": true,
                                "elapsed_ms": 0
                            }))?
                        );
                    } else {
                        println!(
                            "[turbo-lean] Synced with {} in 0 ms: pulled {} actions ({} blobs), pushed 0 actions (0 blobs)",
                            remote, pulled.0, pulled.1
                        );
                    }
                    return Ok(());
                }
            }
            if push {
                if db_warm_on_open {
                    if let Some(((p_acts, p_blobs, p_raw, p_pack, p_noop), rem_dm)) =
                        pack::try_stateless_push_sync(&resolved_cache_root, &base)
                    {
                        if rem_dm.is_none() {
                            if cli.json {
                                println!(
                                    "{}",
                                    serde_json::to_string_pretty(&serde_json::json!({
                                        "status": "synced",
                                        "mode": "push_only",
                                        "remote": remote,
                                        "pulled_actions": 0,
                                        "pulled_blobs": 0,
                                        "pulled_pack_bytes": 0,
                                        "pushed_actions": p_acts,
                                        "pushed_blobs": p_blobs,
                                        "pushed_raw_bytes": p_raw,
                                        "pushed_pack_bytes": p_pack,
                                        "delta_push_noop": p_noop,
                                        "elapsed_ms": 0
                                    }))?
                                );
                            } else {
                                println!(
                                    "[turbo-lean] Delta-pushed to {} in 0 ms: {} actions ({} blobs, {} bytes)",
                                    remote, p_acts, p_blobs, p_pack
                                );
                            }
                            return Ok(());
                        }
                        prefetched_manifest = Some(std::thread::spawn(move || rem_dm));
                    } else {
                        prefetched_manifest = Some(std::thread::spawn(move || {
                            let url = format!("{}/manifest", base);
                            pack::http_request("GET", &url, "application/json", &[])
                                .ok()
                                .and_then(|bytes| serde_json::from_slice(&bytes).ok())
                        }));
                    }
                } else {
                    prefetched_manifest = Some(std::thread::spawn(move || {
                        let url = format!("{}/manifest", base);
                        pack::http_request("GET", &url, "application/json", &[])
                            .ok()
                            .and_then(|bytes| serde_json::from_slice(&bytes).ok())
                    }));
                }
            } else if !db_warm_on_open {
                let is_loopback = pack::is_loopback_http_url(&base);
                let url = if is_loopback {
                    format!("{}/export-local", base)
                } else {
                    format!("{}/export", base)
                };
                let root_for_prestage = resolved_cache_root.clone();
                prefetched_export = Some(std::thread::spawn(move || {
                    let bytes = pack::http_request("GET", &url, "application/octet-stream", &[])?;
                    let prestaged = pack::try_parse_v3_header(&bytes).and_then(|manifest| {
                        let pub_guard =
                            crate::db::acquire_cas_publication_guard(&root_for_prestage).ok()?;
                        pack::prestage_blobs_from_shared_cas(&root_for_prestage, &manifest)
                            .map(|(staged, n)| (manifest, staged, n, pub_guard))
                    });
                    Ok((bytes, prestaged))
                }));
            }
        }
    }

    // An `--ephemeral` check never opens the shared store writable: no replay/bootstrap/migration.
    let ephemeral_check = matches!(&cli.command, Commands::Check { ephemeral: true, .. });
    let mut store = if ephemeral_check { db::TurboStore::open_ephemeral(cli.cache_dir.as_deref())? } else { zygote::open_store_with_retry(cli.cache_dir.as_deref())? };
    // Dependency cones installed in this store are consulted unless explicitly disabled.
    if shm_cache::parse_relaxed_bool(&std::env::var("TURBO_LEAN_NO_DEP_CONES").unwrap_or_default())
        != Some(true)
    {
        module_builder::set_dep_cone_store_root(Some(&store.root));
    }

    // Open the Lake-input memo window for this command (see `reset_lake_inputs_tag_memo`). A CLI
    // process runs one command, so this is belt-and-braces here; `serve` and the MCP server call it
    // per request, which is what actually bounds it.
    module_builder::reset_lake_inputs_tag_memo();

    if matches!(
        &cli.command,
        Commands::Build { .. }
            | Commands::Check { .. }
            | Commands::CiVerify { base: Some(_), .. }
            | Commands::PrVerify { .. }
    ) && !ephemeral_check
    {
        if let Some(ref ap_dir) = dir {
            let ap_untrusted = matches!(&cli.command, Commands::Build { trust_domain, .. } if trust_domain.starts_with("untrusted"))
                || matches!(&cli.command, Commands::CiVerify { mode, .. } | Commands::PrVerify { mode, .. } if mode == "untrusted");
            cache_sync::maybe_auto_pull_on_cold_build(&mut store, ap_dir, rev, false, ap_untrusted);
        }
    }

    match cli.command {
        Commands::Cache { command } => cache_sync::run_cache_command(&mut store, cli.json, command),
        Commands::Authority { command } => {
            authority_pack::run_authority_command(&mut store, cli.json, &command)
        }

        Commands::Build {
            targets,
            project_dir,
            trust_domain,
            pin_level,
            seed_shards,
            audit,
            diagnostics_out,
            remote,
            native_link,
            lean_native,
            slean_backend,
            ..
        } => {
            if let Some(rem_url) = remote.as_ref().filter(|s| !s.trim().is_empty()) {
                std::env::set_var(rbe::RBE_URL_ENV, rem_url.trim());
            }
            if native_link {
                std::env::set_var(lake_build::NATIVE_LINK_ENV, "1");
            }
            if let Some(ln_bin) = lean_native.as_ref().filter(|p| !p.as_os_str().is_empty()) {
                std::env::set_var(lake_build::LEAN_NATIVE_BIN_ENV, ln_bin);
            }
            if let Some(sb_bin) = slean_backend.as_ref().filter(|p| !p.as_os_str().is_empty()) {
                std::env::set_var(module_builder::SLEAN_BACKEND_ENV, sb_bin);
            }
            lake_build::run_build_command_with_diagnostics_and_audit(
                &mut store,
                cli.json,
                targets,
                project_dir,
                trust_domain,
                pin_level,
                seed_shards,
                diagnostics_out.as_deref(),
                audit,
            )
        }
        Commands::AuditAxioms { .. } => unreachable!("AuditAxioms handled before run()"),

        Commands::HydrateTraces { project_dir } => {
            lake_build::run_hydrate_traces_command(cli.json, project_dir)
        }

        Commands::Check {
            file,
            decl,
            project_dir,
            jobs,
            parallel_shards,
            remote_http,
            timeout,
            kernel,
            emit_olean,
            ephemeral,
            allow_sorry,
            mode,
            untrusted,
            disallow_statement_changes,
            ..
        } => {
            if ephemeral && decl.is_none() {
                anyhow::bail!("`--ephemeral` requires `--decl` (speculative single-decl agent checks only)");
            }
            let env_trust_untrusted = std::env::var("TURBO_LEAN_TRUST_DOMAIN")
                .ok()
                .map(|v| {
                    let t = v.trim();
                    t.eq_ignore_ascii_case("untrusted") || t.starts_with("untrusted:")
                })
                .unwrap_or(false);
            let is_untrusted = untrusted
                || env_trust_untrusted
                || mode.eq_ignore_ascii_case("untrusted")
                || mode.starts_with("untrusted:");
            if !untrusted && !mode.eq_ignore_ascii_case("trusted") && !is_untrusted {
                anyhow::bail!(
                    "Invalid `--mode {}` for `turbo-lean check`: expected `trusted` or `untrusted`",
                    mode
                );
            }
            if allow_sorry && is_untrusted {
                anyhow::bail!(
                    "`--allow-sorry` is strictly restricted to trusted interactive `turbo-lean check` and cannot be combined with `--untrusted` or `--mode untrusted`"
                );
            }
            if emit_olean && allow_sorry {
                anyhow::bail!("`--emit-olean` cannot be combined with `--allow-sorry`");
            }
            if is_untrusted {
                anyhow::bail!(
                    "`turbo-lean check` is an interactive trusted command; for untrusted verification use `turbo-lean pr-verify --mode untrusted` or `turbo-lean ci-verify --mode untrusted`"
                );
            }
            if let Some(ref k) = kernel {
                let sel = kernel::KernelEngineSelection::parse_selection(k)?;
                std::env::set_var(kernel::KERNEL_ENGINE_ENV, sel.as_str());
                std::env::remove_var(kernel::KERNEL_ENGINE_FROM_CONFIG_ENV);
            }
            if disallow_statement_changes {
                std::env::set_var(lake_build::DISALLOW_STATEMENT_CHANGES_ENV, "1");
            }
            // Build the proof worker (and the `--allow-macro-cmd` plugins) before `--timeout`
            // or any request budget starts: the check's clock runs from process start, so it
            // restarts after this process built or waited for the worker. The worker is the one
            // of the project the check runs in, which `.` may only contain (`check proj/A.lean`).
            let _budget_restart = if remote_http.is_none() {
                // Refuse a bad Lake config or an unknown `--decl` before the worker build (#815).
                check::check_static_preflight(&file, &project_dir, decl.as_deref())?;
                let worker_project = check::check_project_dir(&file, &project_dir);
                // Zero-lock: an `--ephemeral` check never builds workers or poison plugins.
                let built = if ephemeral {
                    None
                } else {
                    let built = zygote::ensure_worker_for_project(&worker_project, Some(&store.root))?;
                    if splitter::allow_macro_cmd_enabled() {
                        zygote::ensure_poison_plugins_for_project(&worker_project, &store.root)?;
                    }
                    Some(built)
                };
                built.map(|_| phase_timing::activate_phase_timer(&phase_timing::PhaseTimer::new()))
            } else {
                None
            };
            if timeout > 0 {
                let file_disp = file.display().to_string();
                let decl_disp = decl.clone();
                std::thread::spawn(move || {
                    std::thread::sleep(
                        std::time::Duration::from_secs(timeout)
                            .saturating_add(std::time::Duration::from_millis(500)),
                    );
                    match decl_disp {
                        Some(d) => eprintln!(
                            "[turbo-lean] ERROR: check timed out after {}s for `{}` in {}",
                            timeout, d, file_disp
                        ),
                        None => eprintln!(
                            "[turbo-lean] ERROR: check timed out after {}s for {}",
                            timeout, file_disp
                        ),
                    }
                    exit_with_receipt(124, None);
                });
            }
            let done_flag = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
            if !cli.json && std::env::var("TURBO_LEAN_NO_PROGRESS").is_err() {
                let done_watch = done_flag.clone();
                let file_disp = file.display().to_string();
                let decl_disp = decl.clone();
                std::thread::spawn(move || {
                    let t_start = std::time::Instant::now();
                    loop {
                        std::thread::sleep(std::time::Duration::from_secs(5));
                        if done_watch.load(std::sync::atomic::Ordering::Relaxed) {
                            break;
                        }
                        let elapsed_s = t_start.elapsed().as_secs();
                        let what = match decl_disp {
                            Some(ref d) => format!("`{d}` in {file_disp}"),
                            None => file_disp.clone(),
                        };
                        match phase_timing::check_activity() {
                            "" => eprintln!("[turbo-lean] still checking {what} ({elapsed_s}s elapsed)..."),
                            phase => eprintln!("[turbo-lean] {phase} for {what} ({elapsed_s}s elapsed)..."),
                        }
                    }
                });
            }
            phase_timing::record_active_span_since("setup", run_setup_started);
            let res = check::run_check_command_with_options(
                &mut store,
                db_warm_on_open,
                cli.json,
                file,
                decl,
                project_dir,
                jobs,
                parallel_shards,
                remote_http,
                emit_olean,
                allow_sorry,
            );
            done_flag.store(true, std::sync::atomic::Ordering::Relaxed);
            res
        }

        Commands::Impact { .. } => unreachable!("handled before opening SQLite store"),

        Commands::FastCheck {
            file,
            decl,
            backend,
            project_dir,
        } => {
            let file = under_project_dir(project_dir.as_deref(), &file);
            if !matches!(backend.trim().to_ascii_lowercase().as_str(), "cpu" | "auto") {
                anyhow::bail!(
                    "Unsupported fast-check backend `{backend}` (only local multi-core `cpu` / `auto` is supported)"
                );
            }
            fast_check::run_fast_check_command(&mut store, cli.json, file, decl)
        }

        Commands::Falsify { file, decl, budget_ms } => {
            funnel::run_falsify_command(&file, decl.as_deref(), budget_ms, cli.json)
        }

        Commands::Status => {
            let st = store.storage_status()?;
            if cli.json {
                println!("{}", serde_json::to_string_pretty(&st)?);
            } else {
                println!("=== turbo-lean Machine-Wide CAS & Coordinator Status ===");
                println!("Cache Root              : {}", st.cache_root);
                println!("Completed Actions       : {}", st.total_actions);
                println!("Stored Immutable Blobs  : {}", st.total_blobs);
                println!("Total Shard Cache Hits  : {}", st.total_shard_hits);
                println!("Saved Compute Time      : {} ms", st.saved_compute_ms);
                println!("Active Worktrees        : {}", st.active_worktrees);
                println!("In-Flight Singleflights : {}", st.active_inflight_leases);
                println!("Coalesced Agent Saves   : {}", st.total_coalesced_waits);
                println!(
                    "Cached FastCheck Bins   : {} ({:.2} MiB)",
                    st.fastcheck_cached_bins,
                    st.fastcheck_cached_bytes as f64 / (1024.0 * 1024.0)
                );
                println!(
                    "Total Logical Bytes     : {:.2} MiB",
                    st.total_logical_bytes as f64 / (1024.0 * 1024.0)
                );
                println!(
                    "  - Reclaimable (nlink=1): {:.2} MiB",
                    st.reclaimable_bytes as f64 / (1024.0 * 1024.0)
                );
                println!(
                    "  - Retained by Worktrees: {:.2} MiB",
                    st.worktree_retained_bytes as f64 / (1024.0 * 1024.0)
                );
                println!(
                    "  - Pinned (main/stdlib) : {:.2} MiB",
                    st.pinned_bytes as f64 / (1024.0 * 1024.0)
                );
            }
            Ok(())
        }

        Commands::Gc {
            max_reclaimable_bytes,
            prune_worktrees_older_than_secs,
            keep_pinned,
            project_dir: _,
        } => {
            let report = store.run_gc(
                max_reclaimable_bytes,
                prune_worktrees_older_than_secs,
                keep_pinned,
            )?;
            if cli.json {
                println!("{}", serde_json::to_string_pretty(&report)?);
            } else {
                println!(
                    "[turbo-lean] GC complete: pruned {} worktrees, evicted {} actions ({} blobs), cleaned {} staging files, pruned {} fastcheck bins, reaped {} zygotes, freed {} bytes ({} bytes remaining reclaimable)",
                    report.pruned_worktrees,
                    report.evicted_actions,
                    report.unlinked_blobs,
                    report.cleaned_staging_files,
                    report.pruned_fastcheck_bins,
                    report.reaped_zygote_workers,
                    report.freed_reclaimable_bytes,
                    report.remaining_reclaimable_bytes
                );
            }
            Ok(())
        }

        Commands::Export {
            output,
            portable_only,
            signing_key,
            cone,
            project_dir,
            delta_from,
            allow_empty,
        } => pack::run_export_command_with_delta(
            &store,
            cli.json,
            output,
            portable_only,
            signing_key,
            cone,
            project_dir,
            delta_from,
            allow_empty,
        ),

        Commands::Import {
            input,
            trust_domain,
            trusted_pubkey,
            allow_unattested_trusted,
            expected_sha256,
        } => pack::run_import_command(
            &mut store,
            cli.json,
            input,
            trust_domain,
            trusted_pubkey,
            allow_unattested_trusted,
            expected_sha256,
            prefetched_import,
        ),

        Commands::Sync {
            remote,
            push,
            bidirectional,
            trust_domain,
            trusted_pubkey,
            allow_unattested_trusted,
            expected_sha256,
        } => pack::run_sync_command(
            &mut store,
            cli.json,
            remote,
            push,
            bidirectional,
            trust_domain,
            trusted_pubkey,
            allow_unattested_trusted,
            expected_sha256,
            prefetched_export,
            prefetched_manifest,
        ),

        Commands::Serve {
            listen,
            gpu_enable,
            api_token,
            allow_unauthenticated_local,
        } => pack::run_server_with_auth(
            cli.cache_dir.as_deref(),
            &listen,
            gpu_enable,
            api_token.as_deref(),
            allow_unauthenticated_local,
        ),

        Commands::CiVerify {
            mode,
            project_dir,
            receipt,
            signing_key,
            seed_shards,
            scope,
            ..
        } => {
            if mode != "untrusted" {
                // #791: put the persisted dependency-closure memo back; prefetch it when cold.
                module_builder::warm_import_closure_when_cold(&project_dir);
            }
            pr_verify::run_ci_verify_command(
                &mut store,
                cli.json,
                mode,
                project_dir,
                receipt,
                signing_key,
                seed_shards,
                scope,
            )
        }

        Commands::SeedShards {
            project_dir,
            trust_domain,
            require_olean,
            ..
        } => pr_verify::run_seed_shards_command(
            &mut store,
            cli.json,
            project_dir,
            trust_domain,
            require_olean,
        ),

        Commands::SeedOleans {
            project_dir,
            targets,
            jobs,
            ..
        } => module_builder::run_seed_oleans_command(
            &mut store,
            cli.json,
            project_dir,
            targets,
            jobs,
        ),

        Commands::VerifyReceipt {
            receipt,
            receipt_flag,
            expected_interface_hash,
            expected_action_key,
            baseline_receipt,
            verify_pubkey,
            require_signature,
        } => pr_verify::run_verify_receipt_command(
            cli.json,
            receipt,
            receipt_flag,
            expected_interface_hash,
            expected_action_key,
            baseline_receipt,
            verify_pubkey,
            require_signature,
        ),

        Commands::PrVerify {
            project_dir,
            base,
            mode,
            disallow_statement_changes,
            receipt,
            signing_key,
            remote_http,
            scope,
            cone_stats,
            max_cone_jobs,
            nanoda_bin,
            ..
        } => pr_verify::run_pr_verify_command(
            &mut store,
            cli.json,
            project_dir,
            base,
            mode,
            disallow_statement_changes,
            receipt,
            signing_key,
            remote_http,
            scope,
            cone_stats,
            max_cone_jobs,
            nanoda_bin,
        ),

        Commands::AgentStep {
            file,
            decl,
            project_dir,
            low_memory,
        } => fast_check::run_agent_step_command(
            &mut store,
            &file,
            decl.as_deref(),
            project_dir.as_deref(),
            low_memory,
            cli.json,
        ),

        Commands::AuditSpec {
            files,
            decl,
            policy,
            config,
            forbid_namespaces,
            forbid_decl_kinds,
            require_nonempty,
            kernel,
            proved_runs,
            trusted_manifest,
            ..
        } => fast_check::run_audit_spec_command_with_proved_runs(
            &files,
            decl.as_deref(),
            cli.json,
            policy.as_deref(),
            config.as_deref(),
            &forbid_namespaces,
            &forbid_decl_kinds,
            require_nonempty,
            kernel,
            proved_runs,
            trusted_manifest.as_deref(),
        ),

        Commands::SpecCard {
            files,
            decl,
            policy,
            config,
            public_only,
        } => fast_check::run_spec_card_command(
            &files,
            decl.as_deref(),
            cli.json,
            policy.as_deref(),
            config.as_deref(),
            public_only,
        ),

        Commands::VerifyBatch {
            project_dir,
            imports,
            timeout_ms,
            allow_sorry,
            jobs,
        } => {
            let proj_dir = project_dir
                .map(|p| lake_build::find_project_root(&p))
                .unwrap_or_else(|| lake_build::find_project_root(std::path::Path::new(".")));
            if lake_build::has_lake_config(&proj_dir) {
                module_builder::try_project_lake_inputs_tag(&proj_dir)?;
            }
            let toolchain = lake_build::detect_toolchain(&proj_dir);
            anyhow::ensure!(
                server::is_toolchain_installed(&toolchain),
                "toolchain '{}' is not installed",
                toolchain
            );
            let caller_cwd = std::env::current_dir()?;
            let caller_cwd_utf8 = module_builder::path_to_utf8_lean_path_entry(&caller_cwd)?;
            let (mut env_vars, lean_bin, req_lp) = if lake_build::has_lake_config(&proj_dir) {
                let (ev, _) = lake_build::resolve_lake_env(&store, &proj_dir)?;
                let lp = ev.get("LEAN_PATH").cloned().unwrap_or_default();
                let (_, lb) = pack::resolve_server_lean_env_and_bin(&store, &toolchain, &lp)?;
                (ev, lb, lp)
            } else {
                let caller_lp = module_builder::caller_lean_path_utf8()?.unwrap_or_default();
                let (ev, lb) = pack::resolve_server_lean_env_and_bin(&store, &toolchain, &caller_lp)?;
                let lp = ev.get("LEAN_PATH").cloned().unwrap_or_default();
                (ev, lb, lp)
            };
            for (k, v) in std::env::vars() {
                if k != "LEAN_PATH" {
                    env_vars.entry(k).or_insert(v);
                }
            }
            if lake_build::has_lake_config(&proj_dir) {
                let canon_proj = proj_dir.canonicalize().unwrap_or_else(|_| proj_dir.clone());
                env_vars.insert(
                    "TURBO_LEAN_PROJECT_DIR".to_string(),
                    canon_proj.to_string_lossy().to_string(),
                );
            }
            env_vars.insert("TURBO_LEAN_CALLER_CWD".to_string(), caller_cwd_utf8);
            // B1: enforce strict standard axioms only (clear ambient/project TURBO_LEAN_ALLOWED_AXIOMS
            // and set TURBO_LEAN_STRICT_STANDARD_AXIOMS=1) so candidates cannot abuse allowlists.
            let env_vars = mcp::build_strict_soundness_env(&env_vars);
            // Raise the per-worker RSS recycling ceiling to 75% of host RAM (at least 8 GiB)
            // unless explicitly configured so warm full-Mathlib workers (~5.6 GiB VmRSS including
            // shared mmap/CoW pages) are retained across parallel `--jobs` candidate batches.
            if std::env::var_os("TURBO_LEAN_WORKER_RSS_LIMIT_MB").is_none()
                && std::env::var_os("TURBO_LEAN_MAX_MEMORY_MB").is_none()
            {
                let host_mb = shm_cache::MemoryBudgetGovernor::detect().budget_mb;
                let single_worker_mb = (host_mb.saturating_mul(75) / 100).max(8192);
                std::env::set_var("TURBO_LEAN_WORKER_RSS_LIMIT_MB", single_worker_mb.to_string());
            }
            let eff_jobs = if jobs == 0 { shm_cache::MemoryBudgetGovernor::detect().recommended_parallel_workers(1024).clamp(1, 6) } else { jobs.clamp(1, 16) };
            if eff_jobs > 4 && std::env::var_os("TURBO_LEAN_MAX_IDLE_ZYGOTES").is_none() { std::env::set_var("TURBO_LEAN_MAX_IDLE_ZYGOTES", eff_jobs.max(8).to_string()); }
            if eff_jobs + 3 > 8 && std::env::var_os("TURBO_LEAN_MAX_ZYGOTE_PROCESSES").is_none() { std::env::set_var("TURBO_LEAN_MAX_ZYGOTE_PROCESSES", (eff_jobs + 4).to_string()); }
            let in_process_session = zygote::enter_in_process_zygote_session();
            let lean_args: Vec<String> = module_builder::resolve_project_config(&proj_dir)
                .ok()
                .map(|cfg| {
                    module_builder::compose_flat_filtered_args_with_options(
                        &cfg.root_pkg.weak_lean_args,
                        &cfg.root_pkg.more_lean_args,
                        &cfg.root_pkg.lean_options,
                    )
                })
                .unwrap_or_default();
            let format_imports = |raw: &str| -> String {
                raw.split([',', '\n'])
                    .map(str::trim)
                    .filter(|s| !s.is_empty())
                    .map(|s| {
                        if s.starts_with("import ") {
                            s.to_string()
                        } else {
                            format!("import {s}")
                        }
                    })
                    .collect::<Vec<_>>()
                    .join("\n")
            };
            struct SharedBatchEnv {
                _session: zygote::InProcessZygoteSessionGuard,
                toolchain: String, req_lp: String, env_vars: std::collections::HashMap<String, String>, lean_bin: PathBuf,
                lean_args: Vec<String>, allow_sorry: bool, out: std::sync::Arc<OrderedBatchOut<std::io::Stdout>>,
                cached_ctx: std::sync::RwLock<Option<(String, std::sync::Arc<zygote::ResolvedZygoteContext>)>>,
            }
            impl SharedBatchEnv {
                fn eval_cmd(&self, st: &db::TurboStore, full_src: &str, req_timeout: u64, req_id: Option<serde_json::Value>,
                            expected_decls: &std::collections::BTreeMap<String, String>) -> String {
                    #[cfg(test)]
                    if let Some(rid) = req_id.as_ref().map(ToString::to_string) {
                        if let Ok(s) = std::env::var("TL_TEST_VB_HOLD_SPEC") {
                            for (k, ms) in s.split(',').filter_map(|p| p.split_once(':')) { if k == rid { if let Ok(d) = ms.parse::<u64>() { std::thread::sleep(std::time::Duration::from_millis(d)); } } }
                        }
                        if let Some((k, p)) = std::env::var("TL_TEST_VB_MARKER").ok().as_deref().and_then(|m| m.split_once(':')).map(|(k, p)| (k.to_string(), p.to_string())) { if k == rid { let _ = std::fs::write(p, b"1"); } }
                        if std::env::var("TL_TEST_VB_PANIC_ID").ok().as_deref() == Some(rid.as_str()) { panic!("injected verify-batch worker panic"); }
                    }
                    let (t_req, raw_csv) = (std::time::Instant::now(), zygote::split_imports_csv_for_batch(full_src));
                    let rep = (|| -> Result<zygote::ZygoteEvalReply> {
                        let hit = self.cached_ctx.read().unwrap_or_else(|e| e.into_inner()).as_ref().filter(|(k, c)| k == &raw_csv && zygote::zygote_context_is_still_fresh(c)).map(|(_, c)| c.clone());
                        let arc = match hit {
                            Some(c) => c,
                            None => {
                                let mut wg = self.cached_ctx.write().unwrap_or_else(|e| e.into_inner());
                                if let Some((_, c)) = wg.as_ref().filter(|(k, c)| k == &raw_csv && zygote::zygote_context_is_still_fresh(c)) { c.clone() } else {
                                    let r = std::sync::Arc::new(zygote::try_resolve_zygote_context(&self.toolchain, &self.req_lp, &self.env_vars, &self.lean_bin, &raw_csv)?);
                                    *wg = Some((raw_csv.clone(), r.clone())); r
                                }
                            }
                        };
                        zygote::eval_with_zygote_pool_audit_all_with_context(st, &self.toolchain, &self.req_lp, &self.env_vars, &self.lean_bin, full_src, None, Some(req_timeout), &self.lean_args, self.allow_sorry, Some(arc.as_ref()))
                    })();
                    match rep {
                        Ok(r) => {
                            let has_sorry = zygote::reply_uses_sorry(&r);
                            let (mut errors, mut expected_ok) = (r.errors.clone(), true);
                            for (decl_name, exp_hash) in expected_decls {
                                match r.decl_types.get(decl_name) {
                                    Some(actual) if actual == exp_hash => {}
                                    Some(actual) => { expected_ok = false; errors.push(format!("statement hash mismatch for `{decl_name}`: expected {exp_hash}, got {actual}")); }
                                    None => { expected_ok = false; errors.push(format!("expected declaration `{decl_name}` missing from kernel decl_types")); }
                                }
                            }
                            let accepted = r.ok && r.import_ok && r.kernel_gate_active && !r.crashed && !r.timed_out && expected_ok && (self.allow_sorry || !has_sorry);
                            serde_json::json!({"id": req_id, "ok": accepted, "sorry": has_sorry, "timed_out": r.timed_out, "env_cache_hit": r.env_cache_hit, "import_us": r.import_us, "elab_us": r.elab_us, "elapsed_ms": t_req.elapsed().as_millis() as u64, "errors": errors, "messages": r.messages, "used_constants": r.used_constants, "decl_types": r.decl_types}).to_string()
                        }
                        Err(e) => serde_json::json!({"id": req_id, "ok": false, "elapsed_ms": t_req.elapsed().as_millis() as u64, "errors": [format!("{e:#}")]}).to_string(),
                    }
                }
            }
            let max_pending = (eff_jobs * 4).max(8);
            let mut current_imports = imports.as_deref().map(format_imports).unwrap_or_default();
            // N1: 64 MiB admission threshold bounds out-of-order buffered replies before pausing admission.
            let shared = std::sync::Arc::new(SharedBatchEnv {
                _session: in_process_session,
                toolchain, req_lp, env_vars, lean_bin, lean_args, allow_sorry, cached_ctx: std::sync::RwLock::new(None),
                out: OrderedBatchOut::new(std::io::stdout(), max_pending, 64 * 1024 * 1024),
            });
            let mut next_seq = 0u64;
            if !current_imports.is_empty() {
                let (tw, warm_src) = (std::time::Instant::now(), format!("{current_imports}\ntheorem _tl_warmup : True := trivial\n"));
                let raw_csv = zygote::split_imports_csv_for_batch(&warm_src);
                let resolved = std::sync::Arc::new(zygote::try_resolve_zygote_context(&shared.toolchain, &shared.req_lp, &shared.env_vars, &shared.lean_bin, &raw_csv)?);
                let rep = zygote::eval_with_zygote_pool_audit_all_with_context(&store, &shared.toolchain, &shared.req_lp, &shared.env_vars, &shared.lean_bin, &warm_src, None, Some(timeout_ms.max(1000)), &shared.lean_args, allow_sorry, Some(resolved.as_ref()))?;
                *shared.cached_ctx.write().unwrap_or_else(|e| e.into_inner()) = Some((raw_csv, resolved));
                shared.out.emit_immediate(next_seq, serde_json::json!({"ok": rep.ok && rep.import_ok && !rep.crashed && !rep.timed_out, "warmed": true, "elapsed_ms": tw.elapsed().as_millis() as u64, "errors": rep.errors}).to_string())?;
                next_seq += 1;
            }
            type OwnedTask = (SeqTicket<std::io::Stdout>, String, u64, Option<serde_json::Value>, std::collections::BTreeMap<String, String>);
            let (mut tx_opt, mut pool_workers) = (None, Vec::new());
            if eff_jobs > 1 {
                let stores: Vec<db::TurboStore> = (0..eff_jobs).map(|_| db::TurboStore::open(Some(&store.root))).collect::<Result<_>>()?;
                let (tx, rx) = std::sync::mpsc::sync_channel::<OwnedTask>(max_pending);
                let rx = std::sync::Arc::new(std::sync::Mutex::new(rx));
                let shm = shm_cache::ThreadShmScope::capture();
                for wst in stores {
                    let (rx_c, sh_c, shm_c) = (rx.clone(), shared.clone(), shm.clone());
                    pool_workers.push(std::thread::Builder::new().stack_size(16 * 1024 * 1024).spawn(move || {
                        let _g = shm_c.enter();
                        while let Ok((tk, src, tmo, rid, exp)) = { let r = rx_c.lock().unwrap_or_else(|e| e.into_inner()).recv(); r } {
                            if sh_c.out.is_failed() { break; }
                            let line = sh_c.eval_cmd(&wst, &src, tmo, rid, &exp);
                            if tk.complete(line).is_err() { break; }
                        }
                    })?);
                }
                tx_opt = Some(tx);
            }
            shared.out.spawn_reader(std::io::BufReader::new(std::io::stdin()))?;
            let mut deferred_input_err: Option<std::io::Error> = None;
            loop {
                let raw_line = match shared.out.next_input_line()? {
                    BatchInput::Line(s) => s,
                    BatchInput::Eof => break,
                    BatchInput::ReadErr(e) => { deferred_input_err = Some(e); break; }
                };
                let trimmed = raw_line.trim();
                if trimmed.is_empty() {
                    continue;
                }
                let (seq, t_req) = (next_seq, std::time::Instant::now());
                next_seq += 1;
                let Ok(val) = serde_json::from_str::<serde_json::Value>(trimmed) else {
                    shared.out.emit_immediate(seq, "{\"ok\":false,\"errors\":[\"invalid JSON input\"]}".to_string())?;
                    continue;
                };
                let (req_id, req_timeout) = (val.get("id").cloned(), val.get("timeout_ms").and_then(|v| v.as_u64()).unwrap_or(timeout_ms).max(1000));
                if val.get("imports").is_some() && val.get("cmd").is_some() {
                    shared.out.emit_immediate(seq, serde_json::json!({"id": req_id, "ok": false, "errors": ["request must specify either `imports` or `cmd`, not both"]}).to_string())?;
                    continue;
                }
                if let Some(imp_val) = val.get("imports") {
                    let raw_imp = imp_val.as_str().map(str::to_string).or_else(|| {
                        let arr = imp_val.as_array()?;
                        arr.iter().all(|x| x.is_string()).then(|| arr.iter().filter_map(|x| x.as_str()).collect::<Vec<_>>().join("\n"))
                    });
                    let Some(raw_imp) = raw_imp else {
                        shared.out.emit_immediate(seq, serde_json::json!({"id": req_id, "ok": false, "errors": ["`imports` must be a string or array of strings"]}).to_string())?;
                        continue;
                    };
                    shared.out.wait_until(seq)?;
                    current_imports = format_imports(&raw_imp);
                    *shared.cached_ctx.write().unwrap_or_else(|e| e.into_inner()) = None;
                    let warm_src = format!("{current_imports}\ntheorem _tl_warmup : True := trivial\n");
                    let raw_csv = zygote::split_imports_csv_for_batch(&warm_src);
                    let rep = (|| -> Result<zygote::ZygoteEvalReply> {
                        let resolved = std::sync::Arc::new(zygote::try_resolve_zygote_context(&shared.toolchain, &shared.req_lp, &shared.env_vars, &shared.lean_bin, &raw_csv)?);
                        let r = zygote::eval_with_zygote_pool_audit_all_with_context(&store, &shared.toolchain, &shared.req_lp, &shared.env_vars, &shared.lean_bin, &warm_src, None, Some(req_timeout), &shared.lean_args, allow_sorry, Some(resolved.as_ref()))?;
                        *shared.cached_ctx.write().unwrap_or_else(|e| e.into_inner()) = Some((raw_csv.clone(), resolved));
                        Ok(r)
                    })();
                    let out = match rep {
                        Ok(r) => serde_json::json!({"id": req_id, "ok": r.ok && r.import_ok && !r.crashed && !r.timed_out, "warmed": true, "elapsed_ms": t_req.elapsed().as_millis() as u64, "errors": r.errors}),
                        Err(e) => serde_json::json!({"id": req_id, "ok": false, "warmed": false, "elapsed_ms": t_req.elapsed().as_millis() as u64, "errors": [format!("{e:#}")]}),
                    };
                    shared.out.emit_immediate(seq, out.to_string())?;
                    continue;
                }
                let Some(cmd_src) = val.get("cmd").and_then(|v| v.as_str()) else {
                    shared.out.emit_immediate(seq, serde_json::json!({"id": req_id, "ok": false, "errors": ["missing `cmd` or `imports` field"]}).to_string())?;
                    continue;
                };
                if verify_batch_cmd_has_forbidden_header(cmd_src) {
                    shared.out.emit_immediate(seq, serde_json::json!({"id": req_id, "ok": false, "errors": ["candidate contains disallowed header or `IO.Process.exit`"]}).to_string())?;
                    continue;
                }
                let stripped = splitter::strip_lean_comments(cmd_src);
                let expected_decls = match val.get("expected") {
                    None | Some(serde_json::Value::Null) => Some(std::collections::BTreeMap::new()),
                    Some(serde_json::Value::Object(map)) if map.values().all(|v| v.is_string()) => Some(map.iter().filter_map(|(k, v)| v.as_str().map(|s| (k.clone(), s.to_string()))).collect()),
                    _ => None,
                };
                let Some(expected_decls) = expected_decls else {
                    shared.out.emit_immediate(seq, serde_json::json!({"id": req_id, "ok": false, "errors": ["`expected` must be a map of decl name to statement hash string"]}).to_string())?;
                    continue;
                };
                let full_src = if stripped.trim_start().starts_with("import ") || current_imports.is_empty() { cmd_src.to_string() } else { format!("{current_imports}\n{cmd_src}") };
                if let Some(ref tx) = tx_opt {
                    let tk = shared.out.admit(seq)?;
                    tx.send((tk, full_src, req_timeout, req_id, expected_decls)).map_err(|_| anyhow::anyhow!("verify-batch worker pool exited unexpectedly"))?;
                } else {
                    shared.out.emit_immediate(seq, shared.eval_cmd(&store, &full_src, req_timeout, req_id, &expected_decls))?;
                }
            }
            drop(tx_opt);
            // F11: await ordered completion (which wakes immediately on any worker/output failure)
            // BEFORE joining workers so unrelated long-running evaluations never delay fatal abort;
            // `SharedBatchEnv` owns `_session`, keeping the zygote session alive until workers exit.
            shared.out.wait_until(next_seq)?;
            for h in pool_workers {
                if h.join().is_err() { shared.out.fail("verify-batch worker panicked"); }
            }
            shared.out.wait_until(next_seq)?;
            if let Some(e) = deferred_input_err { return Err(e.into()); }
            Ok(())
        }

        Commands::Eval {
            file,
            project_dir,
            lean_path,
            timeout_ms,
            verify_determinism,
        } => {
            let source = fs::read_to_string(&file)?;
            let proj_dir = project_dir
                .map(|p| lake_build::find_project_root(&p))
                .unwrap_or_else(|| lake_build::find_project_root(&file));
            if lake_build::has_lake_config(&proj_dir) {
                module_builder::try_project_lake_inputs_tag(&proj_dir)?;
            }
            let toolchain = lake_build::detect_toolchain(&proj_dir);
            if !server::is_toolchain_installed(&toolchain) {
                eprintln!("error: toolchain '{}' is not installed", toolchain);
                exit_with_receipt(1, None);
            }
            let may_declare_inputs = module_builder::workspace_may_declare_lake_inputs(&proj_dir);

            let caller_cwd = std::env::current_dir()?;
            let caller_cwd_utf8 = module_builder::path_to_utf8_lean_path_entry(&caller_cwd)?;
            let (mut env_vars, lean_bin, req_lp) = if let Some(raw_lp) = lean_path {
                let lp = module_builder::anchor_lean_path_str(&raw_lp, Some(&caller_cwd))?;
                let (mut ev, lb) = pack::resolve_server_lean_env_and_bin(&store, &toolchain, &lp)?;
                ev.insert("LEAN_PATH".to_string(), lp.clone());
                (ev, lb, lp)
            } else if !may_declare_inputs
                && !proj_dir.join(".lake/packages").is_dir()
                && proj_dir.join(".lake/build/lib/lean").exists()
                && zygote::has_active_local_zygote_daemon(&store)
            {
                let canon_proj = proj_dir.canonicalize().unwrap_or_else(|_| proj_dir.clone());
                let lp = lake_build::try_resolve_remote_lean_path(&canon_proj, None)?;
                let mut ev = std::collections::HashMap::new();
                ev.insert("LEAN_PATH".to_string(), lp.clone());
                (
                    ev,
                    pack::resolve_server_lean_env_and_bin(&store, &toolchain, &lp)?.1,
                    lp,
                )
            } else if lake_build::has_lake_config(&proj_dir) {
                if let Ok((ev, _)) = lake_build::resolve_lake_env(&store, &proj_dir) {
                    let lp = ev.get("LEAN_PATH").cloned().unwrap_or_default();
                    let (_, lb) = pack::resolve_server_lean_env_and_bin(&store, &toolchain, &lp)?;
                    (ev, lb, lp)
                } else if may_declare_inputs {
                    anyhow::bail!(
                        "Failed to resolve Lake environment for `{}` which declares Lake file inputs: fail-closed eval gate",
                        proj_dir.display()
                    );
                } else {
                    let caller_lp = module_builder::caller_lean_path_utf8()?.unwrap_or_default();
                    let (ev, lb) =
                        pack::resolve_server_lean_env_and_bin(&store, &toolchain, &caller_lp)?;
                    let lp = ev.get("LEAN_PATH").cloned().unwrap_or_default();
                    (ev, lb, lp)
                }
            } else {
                let caller_lp = module_builder::caller_lean_path_utf8()?.unwrap_or_default();
                let (ev, lb) =
                    pack::resolve_server_lean_env_and_bin(&store, &toolchain, &caller_lp)?;
                let lp = ev.get("LEAN_PATH").cloned().unwrap_or_default();
                (ev, lb, lp)
            };

            for (k, v) in std::env::vars() {
                if k != "LEAN_PATH" {
                    env_vars.entry(k).or_insert(v);
                }
            }
            if lake_build::has_lake_config(&proj_dir) {
                let canon_proj = proj_dir.canonicalize().unwrap_or_else(|_| proj_dir.clone());
                env_vars.insert(
                    "TURBO_LEAN_PROJECT_DIR".to_string(),
                    canon_proj.to_string_lossy().to_string(),
                );
            }
            env_vars.insert("TURBO_LEAN_CALLER_CWD".to_string(), caller_cwd_utf8);

            let needs_direct_lean = source.contains("IO.Process.exit")
                || source.lines().take(20).any(|l| {
                    let t = l.split("--").next().unwrap_or(l).trim();
                    t == "module"
                        || t.starts_with("module ")
                        || t.starts_with("public import ")
                        || t.starts_with("meta import ")
                });

            let file_lean_args =
                module_builder::try_resolve_lean_args_for_path(&proj_dir, Some(&file))?;
            let filtered_file_lean_args = module_builder::filter_allowed_lean_args(&file_lean_args);

            let file_audit = splitter::split_lean_source(&source, &[])
                .shards
                .into_iter()
                .map(|sh| sh.name)
                .collect();
            let run_direct_lean = || -> Result<()> {
                use std::io::Write;
                let out = zygote::run_audited_lean_shard(
                    &store,
                    &lean_bin,
                    &env_vars,
                    Some(&proj_dir),
                    &source,
                    &file_audit,
                    &file_lean_args,
                    zygote::eval_request_timeout_ms(timeout_ms),
                )?;
                std::io::stdout().write_all(&out.stdout)?;
                std::io::stderr().write_all(&out.stderr)?;
                std::io::stdout().flush()?;
                std::io::stderr().flush()?;
                #[cfg(unix)]
                {
                    use std::os::unix::process::ExitStatusExt;
                    if let Some(code) = out.status.code() {
                        exit_with_receipt(code, Some(&out.status));
                    } else if let Some(sig) = out.status.signal() {
                        exit_with_receipt(128 + sig, Some(&out.status));
                    }
                }
                exit_with_receipt(out.status.code().unwrap_or(1), Some(&out.status));
            };

            if needs_direct_lean && !cli.json {
                run_direct_lean()?;
            }

            let file_display = file.to_string_lossy().to_string();
            let reply = match zygote::try_local_zygote_eval_with_args(
                &store,
                &env_vars,
                &lean_bin,
                &toolchain,
                &req_lp,
                &source,
                Some(&file_display),
                timeout_ms,
                &filtered_file_lean_args,
            ) {
                Ok(Some(daemon_rep)) => daemon_rep,
                Ok(None) => zygote::eval_with_zygote_pool_opts_with_args(
                    &store,
                    &toolchain,
                    &req_lp,
                    &env_vars,
                    &lean_bin,
                    &source,
                    false,
                    true,
                    Some(&file_display),
                    zygote::eval_request_timeout_ms(timeout_ms),
                    &filtered_file_lean_args,
                )?,
                Err(e) => return Err(e),
            };

            if reply.timed_out {
                if source.contains("#rsgb_") || std::env::var("TURBO_LEAN_RSGB_MODE").is_ok() {
                    println!("RSGB_TIMEOUT");
                } else {
                    eprintln!("[turbo-lean] evaluation timed out after {} ms", timeout_ms);
                }
                exit_with_receipt(124, None);
            }

            if !reply.import_ok && !reply.crashed && !reply.timed_out && !cli.json {
                run_direct_lean()?;
            }

            let mut rendered_stdout = String::new();
            if !reply.stdout.is_empty() {
                rendered_stdout.push_str(&reply.stdout);
                if !reply.stdout.ends_with('\n') {
                    rendered_stdout.push('\n');
                }
            }
            for msg in &reply.messages {
                rendered_stdout.push_str(msg);
                if !msg.ends_with('\n') {
                    rendered_stdout.push('\n');
                }
            }
            if !reply.ok && reply.messages.is_empty() {
                for err in &reply.errors {
                    rendered_stdout.push_str(err);
                    if !err.ends_with('\n') {
                        rendered_stdout.push('\n');
                    }
                }
            }

            let check_det = verify_determinism
                || std::env::var("TURBO_LEAN_VERIFY_DETERMINISM").as_deref() == Ok("1");
            if check_det {
                let lean_out = zygote::run_audited_lean_shard(
                    &store,
                    &lean_bin,
                    &env_vars,
                    Some(&proj_dir),
                    &source,
                    &file_audit,
                    &file_lean_args,
                    zygote::eval_request_timeout_ms(timeout_ms),
                )?;
                let lean_ok = lean_out.status.success();
                if reply.ok != lean_ok
                    || rendered_stdout.as_bytes() != lean_out.stdout.as_slice()
                    || !lean_out.stderr.is_empty()
                {
                    eprintln!(
                        "[turbo-lean eval --verify-determinism] Byte mismatch against `lean {}`!\n  turbo ok={} stdout_len={}\n  lean  ok={} stdout_len={} stderr_len={}",
                        file.display(),
                        reply.ok,
                        rendered_stdout.len(),
                        lean_ok,
                        lean_out.stdout.len(),
                        lean_out.stderr.len()
                    );
                    exit_with_receipt(2, None);
                }
            }

            if cli.json {
                println!("{}", serde_json::to_string_pretty(&reply)?);
                if !reply.ok {
                    exit_with_receipt(1, None);
                }
                return Ok(());
            }

            print!("{}", rendered_stdout);
            if !reply.ok {
                exit_with_receipt(1, None);
            }
            Ok(())
        }

        Commands::WorktreeDedup { project_dir } => {
            lake_build::run_worktree_dedup_command(&store, &project_dir, cli.json)
        }

        Commands::Mcp { project_dir } => {
            mcp::run_mcp_stdio_server(project_dir.as_deref(), cli.cache_dir.as_deref())
        }

        Commands::Analytics { reset } => mcp::run_analytics_command(reset, cli.json),

        Commands::Telemetry {
            action,
            project_dir,
        } => mcp::run_telemetry_command(&action, project_dir.as_deref(), cli.json),

        Commands::Daemon { .. }
        | Commands::PrewarmWorker { .. }
        | Commands::BuildZygoteBroker { .. } => {
            unreachable!("handled before opening SQLite store")
        }
        Commands::RemotePrebuild { .. } => unreachable!("handled before opening SQLite store"),
        Commands::Setup { .. } | Commands::Doctor { .. } => {
            unreachable!("handled before opening SQLite store")
        }
    }
}

/// Directory whose `turbo-lean.toml` configures `export`: the `--cone` project (as resolved by
/// the cone export), none for a whole-store export.
fn export_config_dir(cone: Option<&str>, project_dir: Option<&std::path::Path>) -> Option<PathBuf> {
    cone.map(|_| project_dir.unwrap_or(std::path::Path::new(".")).to_path_buf())
}

#[cfg(test)]
mod export_cli_tests {
    use super::*;
    use clap::Parser;

    #[test]
    fn export_cone_reads_project_config_and_allow_empty_parses() {
        let dir = std::env::temp_dir().join(format!("tl_export_cfg_{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(
            dir.join("turbo-lean.toml"),
            "[host_effects]\ntrust = [\"ProofWidgets.Component.Basic\"]\n",
        )
        .unwrap();
        let p = dir.to_str().unwrap();
        let parse = |args: &[&str]| match Cli::try_parse_from(args).unwrap().command {
            Commands::Export {
                cone,
                project_dir,
                allow_empty,
                ..
            } => (export_config_dir(cone.as_deref(), project_dir.as_deref()), allow_empty),
            _ => unreachable!(),
        };
        let cone = ["turbo-lean", "export", "-o", "x", "--cone", "Main", "-p", p];
        let (cfg, allow_empty) = parse(&cone);
        assert!(!allow_empty);
        let config = splitter::read_project_config(&cfg.unwrap(), None).unwrap().unwrap();
        assert_eq!(
            shm_cache::toml_string_array(&config, "host_effects", "trust").unwrap(),
            ["ProofWidgets.Component.Basic"]
        );
        let (cfg, _) = parse(&["turbo-lean", "export", "-o", "x", "--cone", "Main"]);
        assert_eq!(cfg.as_deref(), Some(std::path::Path::new(".")));
        assert_eq!(parse(&["turbo-lean", "export", "-o", "x", "--allow-empty"]), (None, true));
        std::fs::remove_dir_all(dir).unwrap();
    }
}
