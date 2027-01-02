#!/usr/bin/env python3
"""Permanent reproducible scoreboard: stock Lake vs Turbo-Lean vs slean (default & --olean)."""
from __future__ import annotations

import argparse, concurrent.futures, json, math, os, platform, random, re, signal
import shutil, statistics, subprocess, sys, tempfile, threading, time
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any

REMOTE_CACHE_VARS = (
    "TURBO_LEAN_CACHE_URL", "TURBO_LEAN_CACHE_TOKEN", "TURBO_LEAN_S3_BUCKET",
    "TURBO_LEAN_R2_BUCKET", "TURBO_LEAN_REMOTE_CACHE", "SLEAN_PROOF_CACHE",
    "LAKE_ARTIFACT_CACHE", "MATHLIB_CACHE_DIR", "MATHLIB_CACHE_URL",
)
PINNED_REPOS: dict[str, dict[str, str]] = {
    "batteries": {"url": "https://github.com/leanprover-community/batteries.git", "rev": "fc33805f", "target": ""},
    "verity": {"url": "https://github.com/lfglabs-dev/verity.git", "rev": "18058375ef745f198070b43c0d20bf174379de06", "target": "Verity"},
}


@dataclass
class RunMetrics:
    tool: str
    workload: str
    scenario: str
    trial: int
    exit_code: int
    wall_ms: float
    user_ms: float
    sys_ms: float
    peak_rss_mb: float
    compiled_modules: int
    noop_fastpath: bool
    graph_ms: float | None = None
    fallback_reasons: list[str] = field(default_factory=list)
    official_acceptance: str = "unchecked"
    stdout_tail: str = ""
    stderr_tail: str = ""


def percentile(values: list[float], p: float) -> float:
    if not values:
        return 0.0
    xs = sorted(values)
    k = (len(xs) - 1) * (p / 100.0)
    lo, hi = math.floor(k), math.ceil(k)
    return xs[lo] if lo == hi else xs[lo] + (xs[hi] - xs[lo]) * (k - lo)


def geometric_mean(values: list[float]) -> float:
    if not values or any(v <= 0 for v in values):
        raise ValueError("geometric_mean requires strictly positive values")
    return math.exp(sum(math.log(v) for v in values) / len(values))


def is_elf_binary(path: Path) -> bool:
    try:
        with path.open("rb") as f:
            return f.read(4) == b"\x7fELF"
    except OSError:
        return False


def validate_real_lake(cand: Path) -> Path:
    resolved = cand.resolve()
    if not resolved.is_file() or not is_elf_binary(resolved):
        raise ValueError(f"Lake binary must be a real ELF executable: {cand}")
    if "toolchains" not in resolved.parts:
        raise ValueError(f"Lake binary must live under toolchains/<tc>/bin (not elan/shim): {resolved}")
    return resolved


def resolve_real_lake(elan_home: Path, toolchain: str, explicit: str = "") -> Path:
    if explicit:
        return validate_real_lake(Path(explicit))
    tc_dir = toolchain.replace("/", "--").replace(":", "---")
    return validate_real_lake(elan_home / "toolchains" / tc_dir / "bin" / "lake")


def build_isolated_env(
    tool: str, cache_root: Path, extra_env: dict[str, str] | None = None, allow_remote: bool = False
) -> dict[str, str]:
    env = os.environ.copy()
    if not allow_remote:
        for k in REMOTE_CACHE_VARS:
            env.pop(k, None)
        env["TURBO_LEAN_NO_AUTO_PULL"] = "1"
        env["TURBO_LEAN_NO_REMOTE_TELEMETRY"] = "1"
    env["XDG_CACHE_HOME"] = str(cache_root / "xdg")
    env["TURBO_LEAN_HOME"] = str(cache_root / "tl_home")
    if tool in ("slean-default", "slean-olean"):
        env["SLEAN_CDN"] = "0"
        env["SLEAN_PACK"] = "0" if tool == "slean-olean" else "1"
    if extra_env:
        env.update(extra_env)
    return env


def parse_build_telemetry(tool: str, out: str, err: str) -> tuple[int, bool, float | None, list[str]]:
    text = out + "\n" + err
    compiled, noop, graph_ms, fallbacks = 0, False, None, []
    built_pat = re.compile(r"(?:\bBuilt|\bBuilding)\s+([A-Za-z0-9_.]+)")
    if tool == "turbo-lean":
        m_prog = re.findall(r"compiled=(\d+)", text)
        m_cone = re.findall(r"\b(\d+)\s+compiled\b", text)
        if m_prog:
            compiled = max(int(x) for x in m_prog)
        elif m_cone:
            compiled = max(int(x) for x in m_cone)
        else:
            compiled = len(set(built_pat.findall(text)))
        noop = (
            "noop_fastpath: true" in text
            or "noop_fastpath=true" in text
            or "UP-TO-DATE " in text
        )
        if m_dag := re.search(r"(?:plan_dag|dag)=(\d+)ms", text):
            graph_ms = float(m_dag.group(1))
        fallbacks = [ln.strip()[:200] for ln in text.splitlines() if "WARNING:" in ln or "fallback" in ln.lower() or "tainted=" in ln]
    else:
        compiled = len(set(built_pat.findall(text)))
        noop = (
            ("slean-plan" in text and "replay" in text)
            or (compiled == 0 and "Build completed successfully" in text)
        )
    return compiled, noop, graph_ms, fallbacks[:8]


def _check_acceptance(tool: str, exit_code: int, cwd: Path) -> str:
    if exit_code != 0:
        return "failed"
    if tool == "slean-default":
        return "non_olean_not_stock_verifiable"
    lib_dir = cwd / ".lake" / "build" / "lib"
    return "olean_emitted" if lib_dir.is_dir() and any(lib_dir.rglob("*.olean")) else "unchecked"


def run_timed_cmd(
    cmd: list[str], cwd: Path, env: dict[str, str], tool: str, workload: str, scenario: str, trial: int, timeout_s: int = 600
) -> RunMetrics:
    t0 = time.perf_counter()
    proc = subprocess.Popen(cmd, cwd=str(cwd), env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, start_new_session=True)
    timed_out_ev = threading.Event()
    out_chunks: list[bytes] = []
    err_chunks: list[bytes] = []
    t_out = threading.Thread(target=lambda: out_chunks.append(proc.stdout.read()) if proc.stdout else None)
    t_err = threading.Thread(target=lambda: err_chunks.append(proc.stderr.read()) if proc.stderr else None)
    t_out.start()
    t_err.start()
    def _on_timeout() -> None:
        timed_out_ev.set()
        _kill_pg(proc.pid)
    timer = threading.Timer(timeout_s, _on_timeout)
    timer.start()
    try:
        _, status, ru = os.wait4(proc.pid, 0)
        wall_ms = (time.perf_counter() - t0) * 1000.0
    finally:
        timer.cancel()
        _kill_pg(proc.pid)
        t_out.join(timeout=5)
        t_err.join(timeout=5)
        if proc.stdout:
            proc.stdout.close()
        if proc.stderr:
            proc.stderr.close()
    timed_out = timed_out_ev.is_set()
    rc = 124 if timed_out else (os.waitstatus_to_exitcode(status) if hasattr(os, "waitstatus_to_exitcode") else (status >> 8))
    proc.returncode = rc
    out = b"".join(out_chunks).decode("utf-8", errors="replace")
    err = b"".join(err_chunks).decode("utf-8", errors="replace")
    compiled, noop, graph_ms, fallbacks = parse_build_telemetry(tool, out, err)
    if timed_out:
        fallbacks.append(f"timeout>{timeout_s}s")
    return RunMetrics(
        tool=tool, workload=workload, scenario=scenario, trial=trial, exit_code=rc,
        wall_ms=round(wall_ms, 3), user_ms=round(ru.ru_utime * 1000.0, 3), sys_ms=round(ru.ru_stime * 1000.0, 3),
        peak_rss_mb=round(ru.ru_maxrss / 1024.0, 2), compiled_modules=compiled, noop_fastpath=noop,
        graph_ms=graph_ms, fallback_reasons=fallbacks, official_acceptance=_check_acceptance(tool, rc, cwd),
        stdout_tail=out[-400:], stderr_tail=err[-400:],
    )


def _kill_pg(pid: int) -> None:
    try:
        os.killpg(pid, signal.SIGKILL)
    except OSError:
        pass


def generate_synthetic_project(kind: str, dest: Path, toolchain: str = "leanprover/lean4:v4.37.1") -> tuple[str, Path, Path]:
    """Return (target_lib, mid_module_with_dependents_rel, leaf_module_rel)."""
    dest.mkdir(parents=True, exist_ok=True)
    (dest / "lean-toolchain").write_text(f"{toolchain}\n")
    lib = "Synth"
    (dest / "lakefile.toml").write_text(f'name = "synth_{kind}"\ndefaultTargets = ["{lib}"]\n\n[[lean_lib]]\nname = "{lib}"\n')
    src = dest / lib
    src.mkdir(parents=True, exist_ok=True)
    imports: list[str] = []
    if kind == "synth_diamond":
        (src / "L0.lean").write_text("namespace Synth\ndef v0 : Nat := 1\ntheorem t0 : v0 = 1 := rfl\nend Synth\n")
        for layer in range(1, 6):
            pa = f"L{layer - 1}" if layer == 1 else f"L{layer - 1}A"
            pb = f"L{layer - 1}" if layer == 1 else f"L{layer - 1}B"
            for side in ("A", "B"):
                hdr = f"import {lib}.{pa}\n" + (f"import {lib}.{pb}\n" if pb != pa else "")
                (src / f"L{layer}{side}.lean").write_text(
                    hdr + f"namespace Synth\ndef v{layer}{side} : Nat := {layer}\ntheorem t{layer}{side} : v{layer}{side} = {layer} := rfl\nend Synth\n"
                )
        imports, mid_rel = [f"{lib}.L5A", f"{lib}.L5B"], Path(lib) / "L0.lean"
    elif kind == "synth_wide":
        (src / "Base.lean").write_text("namespace Synth\ndef baseVal : Nat := 42\nend Synth\n")
        for i in range(16):
            (src / f"W{i}.lean").write_text(
                f"import {lib}.Base\nnamespace Synth\ndef w{i} : Nat := baseVal + {i}\ntheorem tw{i} : w{i} = {42 + i} := rfl\nend Synth\n"
            )
            imports.append(f"{lib}.W{i}")
        mid_rel = Path(lib) / "Base.lean"
    elif kind == "synth_deep":
        (src / "D0.lean").write_text("namespace Synth\ndef d0 : Nat := 0\nend Synth\n")
        for i in range(1, 12):
            (src / f"D{i}.lean").write_text(
                f"import {lib}.D{i - 1}\nnamespace Synth\ndef d{i} : Nat := d{i - 1} + 1\ntheorem td{i} : d{i} = {i} := rfl\nend Synth\n"
            )
        imports, mid_rel = [f"{lib}.D11"], Path(lib) / "D0.lean"
    elif kind == "synth_shared_import":
        lines = ["namespace Synth"] + [f"def s{i} (n : Nat) : Nat := n + {i}" for i in range(80)] + ["end Synth"]
        (src / "SharedBase.lean").write_text("\n".join(lines) + "\n")
        for i in range(10):
            (src / f"Client{i}.lean").write_text(
                f"import {lib}.SharedBase\nnamespace Synth\ntheorem c{i} : s{i} 10 = {10 + i} := rfl\nend Synth\n"
            )
            imports.append(f"{lib}.Client{i}")
        mid_rel = Path(lib) / "SharedBase.lean"
    elif kind == "lean_bench":
        (src / "Bench.lean").write_text(
            "namespace Synth\n"
            "theorem arith_omega (a b c : Nat) (h1 : a + b = 100) (h2 : b + c = 150) : a + 2 * b + c = 250 := by omega\n"
            "theorem list_simp (xs : List Nat) : (xs.map (· + 0)).length = xs.length := by simp\nend Synth\n"
        )
        imports, mid_rel = [f"{lib}.Bench"], Path(lib) / "Bench.lean"
    elif kind == "plugin_heavy":
        (src / "MacroMod.lean").write_text(
            "import Lean\nnamespace Synth\nmacro \"sb_const\" n:num : term => `(($n + 1))\n"
            "theorem use_macro : sb_const 41 = 42 := rfl\nend Synth\n"
        )
        imports, mid_rel = [f"{lib}.MacroMod"], Path(lib) / "MacroMod.lean"
    else:
        raise ValueError(f"Unknown synthetic workload: {kind}")
    leaf_rel = Path(f"{lib}.lean")
    (dest / leaf_rel).write_text("\n".join(f"import {m}" for m in imports) + "\n")
    return lib, mid_rel, leaf_rel


def build_command(tool: str, tool_bins: dict[str, str], target: str) -> list[str]:
    args = ["build"] + ([target] if target else [])
    if tool == "lake":
        return [tool_bins["lake"], *args]
    if tool == "turbo-lean":
        return [tool_bins["turbo-lean"], *args]
    if tool in ("slean-default", "slean-olean"):
        if not tool_bins.get("slean-lake"):
            raise ValueError(f"--slean-lake-bin is required for tool `{tool}`")
        return [tool_bins["slean-lake"], *(["--olean"] if tool == "slean-olean" else []), *args]
    raise ValueError(f"Unsupported tool: {tool}")


def apply_unseen_edit(project_dir: Path, mid_rel: Path, leaf_rel: Path, scenario: str, trial: int) -> tuple[Path, str]:
    target_rel = mid_rel if scenario in ("edit_private", "edit_public") else leaf_rel
    p = project_dir / target_rel
    orig = p.read_text()
    snippets = {
        "edit_leaf": f"\ntheorem sb_leaf_{trial} : {trial} + 1 = {trial + 1} := rfl\n",
        "edit_private": f"\nprivate theorem sb_priv_{trial} : {trial} + 2 = {trial + 2} := rfl\n",
        "edit_public": f"\ndef sb_pub_{trial} : Nat := {trial + 100}\n",
        "invalid_proof": f"\ntheorem sb_bad_{trial} : (1 : Nat) = 2 := rfl\n",
    }
    if scenario in snippets:
        p.write_text(orig + snippets[scenario])
    return p, orig


def run_concurrency_matrix(
    tool: str, tool_bins: dict[str, str], base_dir: Path, target: str, leaf_rel: Path,
    workload: str, workers: int, pattern: str, tmp_root: Path
) -> dict[str, Any]:
    worktrees: list[tuple[Path, Path]] = []
    shared_cache = tmp_root / f"shared_cache_{workload}_{tool}_{workers}_{pattern}"
    for i in range(workers):
        wt = tmp_root / f"wt_{workload}_{tool}_{workers}_{pattern}_{i}"
        shutil.copytree(base_dir, wt, symlinks=True)
        if pattern == "independent" or (pattern == "mixed" and i % 2 == 1) or (pattern == "overlapping" and i >= workers // 2):
            leaf = wt / leaf_rel
            if leaf.exists():
                leaf.write_text(leaf.read_text() + f"\ntheorem conc_{pattern}_{i} : {i} = {i} := rfl\n")
        cache = shared_cache if pattern in ("identical", "overlapping", "mixed") else tmp_root / f"cache_{workload}_{tool}_{workers}_{pattern}_{i}"
        worktrees.append((wt, cache))
    cmd = build_command(tool, tool_bins, target)
    t0 = time.perf_counter()
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
        results = list(ex.map(
            lambda idx: run_timed_cmd(cmd, worktrees[idx][0], build_isolated_env(tool, worktrees[idx][1]), tool, workload, f"conc_{workers}_{pattern}", idx),
            range(workers),
        ))
    total_wall_ms = (time.perf_counter() - t0) * 1000.0
    walls = [r.wall_ms for r in results]
    return {
        "tool": tool, "workload": workload, "workers": workers, "pattern": pattern,
        "total_wall_ms": round(total_wall_ms, 2),
        "p50_ms": round(percentile(walls, 50), 2), "p95_ms": round(percentile(walls, 95), 2),
        "fairness_max_over_min": round(max(walls) / max(min(walls), 0.001), 3) if walls else 1.0,
        "total_compiled_modules": sum(r.compiled_modules for r in results),
        "failures": sum(1 for r in results if r.exit_code != 0),
        "peak_rss_mb": max((r.peak_rss_mb for r in results), default=0.0),
    }


def summarize_runs(runs: list[RunMetrics]) -> list[dict[str, Any]]:
    grouped: dict[tuple[str, str, str], list[RunMetrics]] = {}
    for r in runs:
        grouped.setdefault((r.workload, r.scenario, r.tool), []).append(r)
    rows: list[dict[str, Any]] = []
    for (wl, sc, tool), items in sorted(grouped.items()):
        walls = [x.wall_ms for x in items]
        rows.append({
            "workload": wl, "scenario": sc, "tool": tool, "n": len(items),
            "failures": sum(1 for x in items if x.exit_code != 0),
            "p50_ms": round(percentile(walls, 50), 2), "p95_ms": round(percentile(walls, 95), 2),
            "min_ms": round(min(walls), 2), "max_ms": round(max(walls), 2),
            "mean_cpu_ms": round(statistics.mean(x.user_ms + x.sys_ms for x in items), 2),
            "peak_rss_mb": round(max(x.peak_rss_mb for x in items), 2),
            "compiled_sum": sum(x.compiled_modules for x in items),
            "noop_hits": sum(1 for x in items if x.noop_fastpath),
            "official_acceptance": items[-1].official_acceptance,
        })
    return rows


def render_markdown(meta: dict[str, Any], summary: list[dict[str, Any]], conc: list[dict[str, Any]]) -> str:
    lines = [
        "# Permanent Reproducible Scoreboard (v4)", "",
        f"- **Host**: `{meta['host']}` ({meta['cpus']} vCPU) | **Seed**: `{meta['seed']}`",
        f"- **Command**: `{meta['command']}`", "",
        "| Workload | Scenario | Tool | N | Fail | p50 (ms) | p95 (ms) | Peak RSS (MB) | Compiled | Noop | Acceptance |",
        "|---|---|---|---:|---:|---:|---:|---:|---:|---:|---|",
    ]
    for r in summary:
        lines.append(
            f"| {r['workload']} | {r['scenario']} | {r['tool']} | {r['n']} | {r['failures']} | "
            f"{r['p50_ms']} | {r['p95_ms']} | {r['peak_rss_mb']} | {r['compiled_sum']} | "
            f"{r['noop_hits']}/{r['n']} | {r['official_acceptance']} |"
        )
    if conc:
        lines += [
            "", "## Multi-Worktree Concurrency Matrix", "",
            "| Workload | Pattern | Workers | Tool | Total Wall (ms) | p50 (ms) | p95 (ms) | Fairness | Compiled | Fail |",
            "|---|---|---:|---|---:|---:|---:|---:|---:|---:|",
        ]
        for c in conc:
            lines.append(
                f"| {c['workload']} | {c['pattern']} | {c['workers']} | {c['tool']} | {c['total_wall_ms']} | "
                f"{c['p50_ms']} | {c['p95_ms']} | {c['fairness_max_over_min']}x | {c['total_compiled_modules']} | {c['failures']} |"
            )
    return "\n".join(lines) + "\n"


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Permanent reproducible Lake vs Turbo-Lean vs slean scoreboard")
    ap.add_argument("--tools", default="lake,turbo-lean")
    ap.add_argument("--workloads", default="synth_diamond,synth_wide,synth_deep,synth_shared_import")
    ap.add_argument("--scenarios", default="source_cold,noop,edit_leaf,edit_private,edit_public")
    ap.add_argument("--reps", type=int, default=5)
    ap.add_argument("--concurrency", default="")
    ap.add_argument("--patterns", default="identical,independent,overlapping,mixed")
    ap.add_argument("--seed", type=int, default=42)
    ap.add_argument("--toolchain", default="leanprover/lean4:v4.37.1")
    ap.add_argument("--lake-bin", default="")
    ap.add_argument("--turbo-lean-bin", default="turbo-lean")
    ap.add_argument("--slean-lake-bin", default="")
    ap.add_argument("--json-out", default="")
    ap.add_argument("--md-out", default="")
    args = ap.parse_args(argv)
    rng = random.Random(args.seed)
    tools = [t.strip() for t in args.tools.split(",") if t.strip()]
    workloads = [w.strip() for w in args.workloads.split(",") if w.strip()]
    scenarios = [s.strip() for s in args.scenarios.split(",") if s.strip()]
    elan_home = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
    tool_bins = {
        "lake": str(resolve_real_lake(elan_home, args.toolchain, args.lake_bin)) if "lake" in tools else "",
        "turbo-lean": args.turbo_lean_bin, "slean-lake": args.slean_lake_bin,
    }
    runs: list[RunMetrics] = []
    conc_rows: list[dict[str, Any]] = []
    with tempfile.TemporaryDirectory(prefix="sb_v4_") as td:
        root = Path(td)
        for wl in workloads:
            base = root / f"base_{wl}"
            target, mid_rel, leaf_rel = generate_synthetic_project(wl, base, args.toolchain)
            tool_dirs = {t: (root / f"{wl}_{t}", root / f"cache_{wl}_{t}") for t in tools}
            for wt, _ in tool_dirs.values():
                shutil.copytree(base, wt, symlinks=True)
            for sc in scenarios:
                n_reps = 1 if sc in ("source_cold", "dep_warm", "cas_restore") else args.reps
                for trial in range(n_reps):
                    order = list(tools)
                    rng.shuffle(order)
                    for t in order:
                        wt, cache = tool_dirs[t]
                        restore: tuple[Path, str] | None = None
                        if sc == "source_cold":
                            shutil.rmtree(wt / ".lake" / "build", ignore_errors=True)
                            shutil.rmtree(cache, ignore_errors=True)
                        elif sc in ("edit_leaf", "edit_private", "edit_public", "invalid_proof"):
                            restore = apply_unseen_edit(wt, mid_rel, leaf_rel, sc, trial)
                        try:
                            runs.append(run_timed_cmd(build_command(t, tool_bins, target), wt, build_isolated_env(t, cache), t, wl, sc, trial))
                        finally:
                            if sc == "invalid_proof" and restore is not None:
                                restore[0].write_text(restore[1])
            if args.concurrency:
                for w_str in args.concurrency.split(","):
                    for pat in [p.strip() for p in args.patterns.split(",") if p.strip()]:
                        order = list(tools)
                        rng.shuffle(order)
                        for t in order:
                            conc_rows.append(run_concurrency_matrix(t, tool_bins, base, target, leaf_rel, wl, int(w_str.strip()), pat, root))
    meta = {"schema": "turbo_lean_scoreboard_v4", "host": platform.platform(), "cpus": os.cpu_count() or 1, "seed": args.seed, "tools": tools, "tool_bins": tool_bins, "command": " ".join(sys.argv)}
    summary = summarize_runs(runs)
    md = render_markdown(meta, summary, conc_rows)
    if args.json_out:
        Path(args.json_out).write_text(json.dumps({"meta": meta, "summary": summary, "concurrency": conc_rows, "raw_runs": [asdict(r) for r in runs]}, indent=2) + "\n")
    if args.md_out:
        Path(args.md_out).write_text(md)
    print(md)
    return 1 if any(r.exit_code != 0 and r.scenario != "invalid_proof" for r in runs) else 0


if __name__ == "__main__":
    raise SystemExit(main())
