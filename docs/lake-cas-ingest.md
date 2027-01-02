# Ingesting Lake caches and archives into `.tlpack`

`turbo-lean ingest` converts pre-built Lake artifacts into a kernel-replayed `"trusted"`
`TurboStore` and optional `.tlpack` bundle without re-elaborating proofs or executing
`lakefile.lean`. It supports four input layouts: a staged Lake artifact cache (`outputs.jsonl` +
`*.ltar`), a raw `LAKE_CACHE_DIR`, a Lake release archive (`.tar.gz` / `.tgz` / `.tar.zst` /
`.tar`), or a warm `.lake/build`.

For a release, use a fresh, dedicated store, for example `turbo-lean --cache-dir "$(mktemp -d)" --json ingest -p . -o release.tlpack`. Without `--cone`, export can include eligible actions already in the store from other projects. Positional targets select what to build and replay. The export filter does not restrict archive extraction or replay.

## Input modes

### 1. Staged Lake CAS (`outputs.jsonl` + `*.ltar`)

```bash
LAKE_ARTIFACT_CACHE=true LAKE_CACHE_DIR=.lake-cache lake build
lake build --no-build -o outputs.jsonl
lake cache stage outputs.jsonl staged-cache
turbo-lean --json ingest -p . --lake-cache staged-cache -o release.tlpack
```

If `outputs.jsonl` lives outside the cache directory, pass `--mappings outputs.jsonl`.

### 2. Raw `LAKE_CACHE_DIR`

```bash
turbo-lean --json ingest -p . --lake-cache "$LAKE_CACHE_DIR" -o release.tlpack
```

### 3. Release archive (`lake pack` / `lake upload`)

Lake archives can include `bin/`. Ingest skips those entries and restores only `lib/` and `ir/`.

Accepts `.tar.gz`, `.tgz`, `.tar.zst`, or uncompressed `.tar` archives:

```bash
turbo-lean --json ingest -p . --lake-archive build-artifacts.tar.gz -o release.tlpack
```

### 4. Warm `.lake/build`

Omit `--lake-cache` and `--lake-archive` when `.lake/build` is already populated:

```bash
turbo-lean --json ingest -p . -o release.tlpack
```

## Common workflows

**Scoped cone, delta pack, and Ed25519 signing:**

```bash
turbo-lean --json ingest -p . --lake-cache staged-cache \
  --cone MyLib.Main --delta-from prev-release.tlpack \
  --signing-key "$TURBO_LEAN_PACK_SIGNING_KEY" -o delta.tlpack
```

**Fallback compilation:** By default, `ingest` runs fail-closed (`--no-compile`) and aborts if
any required `.olean` is missing. Pass `--allow-compile` only when missing modules should be
elaborated locally.

**Rolling releases with `cache push`:** Pair `ingest` with `cache push` to publish replayed
modules and optional dependency cones to your cache endpoint:

```bash
turbo-lean --json ingest -p . --lake-archive release.tar.gz -o release.tlpack
turbo-lean --json cache push --project-dir .
```

**Consumer hydration:** Import the bundle on a downstream host and run `--audit` with zero
recompilation (omit `--allow-unattested-trusted` when `TURBO_LEAN_PACK_TRUSTED_PUBKEY` is set):

```bash
turbo-lean --json import release.tlpack --allow-unattested-trusted
turbo-lean --json build --audit -p .
```

## Security and soundness model

- **Fail-closed `--no-compile`.** Missing `.olean` files abort ingestion with an error naming
  the missing module unless `--allow-compile` is explicitly passed.
- **No `lakefile.lean` execution.** Discovery and extraction never run user Lean code.
- **In-kernel replay and `KernelGate`.** Every ingested module passes `Environment.replay` and
  `KernelGate` before entering the `"trusted"` store or `.tlpack`. Modules containing `sorry` or
  failing replay are rejected without writing an output bundle.
- **Archive extraction guards.** Tar extraction rejects symlinks, hardlinks, device/FIFO entries,
  absolute paths, `..` traversal components, and archives exceeding the 16 GiB unpacked limit.
- **Private `leantar` staging.** Each `.ltar` blob extracts into a fresh single-directory private
  staging root before verified outputs are promoted.
- **`.hash` verification.** Lake `.hash` sidecars are verified against extracted artifacts so
  stale or mismatched blobs are never silently accepted.

## Flag reference (`IngestOptions`)

| Flag | Description |
| --- | --- |
| `-p`, `--project-dir <DIR>` | Lean project root directory (defaults to current directory). |
| `--lake-cache <DIR>` | Staged Lake cache (`outputs.jsonl` + `*.ltar`) or raw `LAKE_CACHE_DIR`. |
| `--mappings <FILE>` | Explicit path to Lake `outputs.jsonl` mappings file. |
| `--lake-archive <FILE>` | Lake build archive (`.tar.gz`, `.tgz`, `.tar.zst`, or `.tar`). |
| `-o`, `--output <FILE>` | Destination `.tlpack` bundle path. |
| `--portable-only` | Export only portable artifacts (omit host-specific native outputs). |
| `--signing-key <KEY>` | Ed25519 signing key (seed hex or path) for attesting the `.tlpack`. |
| `--cone <TARGET>` | Restrict the exported bundle to the import cone of `<TARGET>`. |
| `--delta-from <FILE>` | Emit a delta `.tlpack` relative to a baseline `.tlpack` manifest. |
| `--allow-compile` | Allow compiling missing `.olean` modules instead of `--no-compile`. |
| `--pin-level <LEVEL>` | Pin-level metadata recorded on exported store entries. |
| `--seed-shards` | Emit check-shard entries alongside module artifacts. |
