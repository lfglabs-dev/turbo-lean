# Opt-In Pin-Free Kernel & Toolchain Provenance Mode

This guide covers opt-in pin-free provenance mode (`--pin-free`, `TURBO_LEAN_PIN_FREE=1`, `[kernel] pin_free = true`) for Lean 4 repositories targeting non-pinned toolchains such as release candidates.

## Pin-free mode (`--pin-free`, `TURBO_LEAN_PIN_FREE=1`, `[kernel] pin_free = true`)

By default, `turbo-lean` enforces exact pins:
- `build.rs` verifies `lean/lakefile.lean`, `lean/lake-manifest.json`, and `.lake/packages/lean-sys` all match one 40-hex commit.
- `con-leche` requires its pinned toolchain and (when requested) receipt SHA-256 pinning.
- `dep_cone` requires every dependency revision in `lake-manifest.json` to be a 40-hex commit.

When pin-free mode is explicitly opted into:
- `TURBO_LEAN_PIN_FREE=1` during `cargo build` downgrades `lean-sys` pin drift / non-40-hex errors to `cargo:warning=` messages.
- `--pin-free` (on `build`, `check`, `ci-verify`, `pr-verify`), `TURBO_LEAN_PIN_FREE=1`, or `[kernel] pin_free = true` in `turbo-lean.toml`:
  - Allows `con-leche` and `alien` probing across non-pinned toolchains while still enforcing checkout-boundary checks, `--help` capability probing, and any explicit `TURBO_CON_LECHE_ALLOWLIST_SHA256` / `TURBO_ALIEN_SHA256` allowlist.
  - Records `pin_free: true` and `kernel_pinned: false` in JSON provenance, binds `pin_free` into `schema_version = 2` verification receipts (`receipt_blake3`; rejected on `schema_version = 1`), and appends `:pin-free` to `shard_cache_digest()` and `ci_action_kernel_tag()` so pin-free and pinned cache entries never collide.
- In `pr-verify` and `ci-verify --base`, `[kernel] pin_free` is read strictly from the trusted `--base` revision; `ci-verify` without `--base` clears config-derived `TURBO_LEAN_PIN_FREE`.
- `[project] exclude` in `turbo-lean.toml` is also honored during `doctor` config checks.

```toml
# turbo-lean.toml
[kernel]
engine = "standard"
pin_free = true
```

```bash
turbo-lean --json build --audit --pin-free --project-dir .
turbo-lean --json pr-verify --mode untrusted --pin-free --base "$BASE_SHA" --project-dir .
```
