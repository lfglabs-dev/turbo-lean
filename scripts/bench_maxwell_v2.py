#!/usr/bin/env python3
"""Wave 0 Maxwell V2 bench harness: validate a receipt JSON, optionally compare two.

Receipt: schema "w0_maxwell_v2_bench" v1; provenance {utc_date, host, toolchain, commit};
cache_state C0..C5; trials[{ttve_ms, wasted_tokens, checks_per_min, peak_anon_rss_mib,
peak_pss_mib, fsync_barriers, wall_ms, work_units, error_count, exit_code}].
Fails closed on work_units == 0, error_count > 0, exit_code != 0, missing cache_state,
or non-finite JSON. --candidate prints paired medians and ratio = candidate/baseline
(cache_state and provenance toolchain/commit must match).
Usage: [--check R | R] [--candidate R] [--json]. Exit: 0 ok, 1 invalid, 2 usage.
"""
from __future__ import annotations

import argparse
import json
import math
import re
import statistics
import sys
from pathlib import Path
from typing import Any

SCHEMA_NAME = "w0_maxwell_v2_bench"
SCHEMA_VERSION = 1
CACHE_STATES = ("C0", "C1", "C2", "C3", "C4", "C5")
METRICS = ("ttve_ms", "wasted_tokens", "checks_per_min", "peak_anon_rss_mib",
           "peak_pss_mib", "fsync_barriers", "wall_ms")
INT_METRICS = ("wasted_tokens", "fsync_barriers")
LOWER_IS_BETTER = frozenset(("ttve_ms", "wasted_tokens", "fsync_barriers", "wall_ms",
                             "peak_anon_rss_mib", "peak_pss_mib"))
TRIAL_INT_FIELDS = ("work_units", "error_count", "exit_code")
_UTC_RE = re.compile(r"^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z$")
_SHA_RE = re.compile(r"^[0-9a-f]{40}$")

def _is_int(v: Any) -> bool:
    return isinstance(v, int) and not isinstance(v, bool)


def _nat(v: Any) -> bool:
    return _is_int(v) and v >= 0


def _nonneg_num(v: Any) -> bool:
    return isinstance(v, (int, float)) and not isinstance(v, bool) and math.isfinite(v) and v >= 0


def check_trial(trial: Any, where: str = "trial") -> list[str]:
    """Validate one trial object; returns a list of errors (empty when valid)."""
    if not isinstance(trial, dict):
        return [f"{where}: must be an object"]
    errors: list[str] = []
    for key in METRICS:
        v = trial.get(key)
        if not (_nat(v) if key in INT_METRICS else _nonneg_num(v)):
            errors.append(f"{where}.{key} must be a non-negative {'integer' if key in INT_METRICS else 'number'}")
    for key in TRIAL_INT_FIELDS:
        if not _nat(trial.get(key)):
            errors.append(f"{where}.{key} must be a non-negative integer")
    wu, ec, rc = (trial.get(k) for k in TRIAL_INT_FIELDS)
    if _nat(wu) and wu == 0:
        errors.append(f"{where}: fail-closed, work_units == 0")
    if _nat(ec) and ec > 0:
        errors.append(f"{where}: fail-closed, error_count > 0")
    if _nat(rc) and rc != 0:
        errors.append(f"{where}: fail-closed, exit_code {rc} != 0")
    return errors


def check_doc(doc: Any) -> list[str]:
    """Validate a whole receipt; returns a list of errors (empty when valid)."""
    if not isinstance(doc, dict):
        return ["top level must be an object"]
    errors: list[str] = []
    sv = doc.get("schema_version")
    if doc.get("schema") != SCHEMA_NAME or not _is_int(sv) or sv != SCHEMA_VERSION:
        errors.append(f"schema/schema_version mismatch: expected {SCHEMA_NAME} v{SCHEMA_VERSION}")
    prov = doc.get("provenance")
    if not isinstance(prov, dict):
        errors.append("`provenance` missing")
    else:
        for key in ("utc_date", "host", "toolchain", "commit"):
            if not isinstance(prov.get(key), str) or not prov[key].strip():
                errors.append(f"`provenance.{key}` missing/empty")
        for key, pat in (("utc_date", _UTC_RE), ("commit", _SHA_RE)):
            if isinstance(prov.get(key), str) and not pat.match(prov[key]):
                errors.append(f"`provenance.{key}` has invalid format")
    cs = doc.get("cache_state")
    if cs is None:
        errors.append("`cache_state` missing")
    elif not isinstance(cs, str) or cs not in CACHE_STATES:
        errors.append(f"`cache_state` must be one of {CACHE_STATES}")
    trials = doc.get("trials")
    if not isinstance(trials, list) or not trials:
        return errors + ["`trials` missing/empty"]
    for idx, trial in enumerate(trials):
        errors.extend(check_trial(trial, f"trials[{idx}]"))
    return errors


def summarize(doc: dict[str, Any]) -> dict[str, Any]:
    """Per-metric medians and totals over a validated receipt's trials."""
    trials = doc["trials"]
    out: dict[str, Any] = {"cache_state": doc["cache_state"], "n": len(trials)}
    for key in METRICS:
        vals = [t[key] for t in trials]
        m = statistics.median(vals)
        out[key] = {"median": int(m) if key in INT_METRICS else round(m, 4)}
    out["work_units_total"] = sum(t["work_units"] for t in trials)
    out["error_count_total"] = sum(t["error_count"] for t in trials)
    return out


def compare(baseline: dict[str, Any], candidate: dict[str, Any]) -> dict[str, Any]:
    """Paired median/ratio comparison of two validated receipts (ratio = candidate/baseline)."""
    errors: list[str] = []
    for label, doc in (("baseline", baseline), ("candidate", candidate)):
        errors.extend(f"{label}: {e}" for e in check_doc(doc))
    if errors:
        return {"ok": False, "errors": errors}
    bc, cc = baseline["cache_state"], candidate["cache_state"]
    if bc != cc:
        errors.append(f"cache_state mismatch: baseline={bc} candidate={cc}")
    bp, cp = baseline["provenance"], candidate["provenance"]
    for key in ("toolchain", "commit"):
        if bp.get(key) != cp.get(key):
            errors.append(f"provenance.{key} mismatch: baseline={bp.get(key)!r} candidate={cp.get(key)!r}")
    if errors:
        return {"ok": False, "errors": errors}
    bs, cs = summarize(baseline), summarize(candidate)
    metrics: dict[str, Any] = {}
    for key in METRICS:
        b, c = bs[key]["median"], cs[key]["median"]
        ratio = round(c / b, 6) if b else None
        improved = None if ratio is None or ratio == 1 else (ratio < 1 if key in LOWER_IS_BETTER else ratio > 1)
        metrics[key] = {"baseline_median": b, "candidate_median": c, "ratio": ratio, "improved": improved}
    return {"ok": True, "cache_state": bc, "baseline_trials": bs["n"],
            "candidate_trials": cs["n"], "metrics": metrics}


def _reject_constant(name: str) -> Any:
    raise ValueError(f"non-finite JSON number `{name}` is not allowed in a receipt")


def _load_json(path: Path) -> Any:
    return json.loads(path.read_text(encoding="utf-8"), parse_constant=_reject_constant)


def _load(path: Path) -> Any:
    try:
        return _load_json(path)
    except (OSError, ValueError) as e:
        print(f"FAIL: cannot read {path}: {e}", file=sys.stderr)
        return None


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--check", type=Path, help="receipt JSON to validate")
    ap.add_argument("receipt", type=Path, nargs="?", help="receipt JSON (same as --check)")
    ap.add_argument("--candidate", type=Path, help="candidate receipt to compare")
    ap.add_argument("--json", action="store_true", help="emit as JSON")
    a = ap.parse_args(argv)
    path = a.check or a.receipt
    if path is None:
        return 2
    doc = _load(path)
    errs = check_doc(doc) if doc is not None else []
    if doc is not None and not errs and a.candidate is None:
        s = summarize(doc)
        if a.json:
            print(json.dumps(s, allow_nan=False))
        else:
            parts = " ".join(f"{k}={s[k]['median']}" for k in METRICS)
            print(f"[w0-bench] {path}: cache_state={s['cache_state']} n={s['n']} {parts} "
                  f"work_units_total={s['work_units_total']} error_count_total={s['error_count_total']}")
        return 0
    if doc is not None and not errs:
        cand = _load(a.candidate)
        if cand is None:
            return 1
        out = compare(doc, cand)
        if a.json:
            print(json.dumps(out, allow_nan=False))
        elif out["ok"]:
            print(f"[w0-bench] compare ok: cache_state={out['cache_state']} "
                  f"baseline_n={out['baseline_trials']} candidate_n={out['candidate_trials']}")
            for key in METRICS:
                print(f"[w0-bench]   {key}: {out['metrics'][key]}")
        else:
            print("\n".join(f"FAIL: {e}" for e in out["errors"]), file=sys.stderr)
        return 0 if out["ok"] else 1
    for e in errs:
        print(f"FAIL: {e}", file=sys.stderr)
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
