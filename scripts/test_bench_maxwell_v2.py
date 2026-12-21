#!/usr/bin/env python3
"""Contract tests for `scripts/bench_maxwell_v2.py` (Wave 0 Maxwell V2 bench harness)."""
from __future__ import annotations

import importlib.util
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parent / "bench_maxwell_v2.py"
CACHE_STATES = ("C0", "C1", "C2", "C3", "C4", "C5")


def load_script():
    spec = importlib.util.spec_from_file_location("bench_maxwell_v2", SCRIPT)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def make_doc(**over):
    def trial(ttve, checks):
        return {"ttve_ms": ttve, "wasted_tokens": 12, "checks_per_min": checks,
                "peak_anon_rss_mib": 1024.0, "peak_pss_mib": 512.0, "fsync_barriers": 3,
                "wall_ms": ttve * 2.0, "work_units": 16, "error_count": 0, "exit_code": 0}
    doc = {"schema": "w0_maxwell_v2_bench", "schema_version": 1,
           "provenance": {"utc_date": "2026-12-21T12:00:00Z", "host": "bench-1",
                          "toolchain": "leanprover/lean4:v4.37.1", "commit": "a" * 40},
           "cache_state": "C3", "trials": [trial(120.0, 30.0), trial(130.0, 26.0), trial(110.0, 34.0)]}
    doc.update(over)
    return doc


class MaxwellV2BenchTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.mod = load_script()

    def _run(self, *args):
        return subprocess.run([sys.executable, str(SCRIPT), *args], capture_output=True, text=True)

    def _write(self, td, name, doc):
        p = Path(td) / name
        p.write_text(json.dumps(doc), encoding="utf-8")
        return p

    def test_valid_receipt_and_cache_states(self):
        self.assertEqual(self.mod.check_doc(make_doc()), [])
        for cs in CACHE_STATES:
            self.assertEqual(self.mod.check_doc(make_doc(cache_state=cs)), [], cs)

    def test_summary_medians_and_totals(self):
        s = self.mod.summarize(make_doc())
        self.assertTrue(all(k in s for k in self.mod.METRICS))
        self.assertEqual((s["n"], s["ttve_ms"]["median"], s["fsync_barriers"]["median"],
                          s["work_units_total"], s["error_count_total"]), (3, 120.0, 3, 48, 0))

    def test_fail_closed_on_work_units_errors_and_exit_code(self):
        for key, bad, needle in (("error_count", 1, "error_count"), ("work_units", 0, "work_units"),
                                 ("work_units", -1, "work_units"), ("error_count", -1, "error_count"),
                                 ("exit_code", 2, "exit_code")):
            d = make_doc(); d["trials"][0][key] = bad
            self.assertTrue(any(needle in e for e in self.mod.check_doc(d)), (key, bad))
        for key in ("work_units", "error_count", "exit_code"):
            d = make_doc(); del d["trials"][0][key]
            self.assertTrue(self.mod.check_doc(d), key)

    def test_cache_state_is_mandatory(self):
        d = make_doc(); del d["cache_state"]
        self.assertTrue(any("cache_state" in e for e in self.mod.check_doc(d)))
        for bad in ("C6", "c3", "", None):
            self.assertTrue(self.mod.check_doc(make_doc(cache_state=bad)), repr(bad))

    def test_schema_trials_metrics_and_provenance(self):
        self.assertTrue(self.mod.check_doc(make_doc(schema_version=2)))
        self.assertTrue(self.mod.check_doc(make_doc(schema_version=True)))
        self.assertTrue(self.mod.check_doc(make_doc(schema="other")))
        self.assertTrue(self.mod.check_doc(make_doc(trials=[])))
        self.assertTrue(self.mod.check_doc([]))
        for key in self.mod.METRICS:
            d = make_doc(); del d["trials"][0][key]
            self.assertTrue(any(key in e for e in self.mod.check_doc(d)), key)
        for key, bad in (("ttve_ms", -1.0), ("fsync_barriers", -1), ("wall_ms", True),
                         ("wasted_tokens", 1.5), ("checks_per_min", "fast"),
                         ("ttve_ms", float("inf")), ("peak_anon_rss_mib", float("nan"))):
            d = make_doc(); d["trials"][0][key] = bad
            self.assertTrue(self.mod.check_doc(d), key)
        for key, bad in (("toolchain", ""), ("utc_date", "yesterday"), ("commit", "not-a-sha"), ("host", None)):
            d = make_doc(); d["provenance"][key] = bad
            self.assertTrue(self.mod.check_doc(d), key)
        d = make_doc(); del d["provenance"]
        self.assertTrue(self.mod.check_doc(d))

    def test_compare_ratios_and_improvement(self):
        cand = make_doc()
        for t in cand["trials"]:
            t["ttve_ms"] /= 2
            t["wasted_tokens"] = 0
            t["checks_per_min"] *= 2
        res = self.mod.compare(make_doc(), cand)
        self.assertTrue(res["ok"])
        self.assertEqual((res["cache_state"], res["baseline_trials"], res["candidate_trials"]), ("C3", 3, 3))
        self.assertAlmostEqual(res["metrics"]["ttve_ms"]["ratio"], 0.5)
        self.assertTrue(res["metrics"]["ttve_ms"]["improved"])
        self.assertTrue(res["metrics"]["checks_per_min"]["improved"])
        self.assertEqual(res["metrics"]["wasted_tokens"]["ratio"], 0.0)
        self.assertTrue(res["metrics"]["wasted_tokens"]["improved"])

    def test_compare_regression_equal_and_zero_baseline(self):
        cand = make_doc()
        for t in cand["trials"]:
            t["wall_ms"] *= 3
        for t in cand["trials"]:
            t["peak_anon_rss_mib"] *= 2
            t["peak_pss_mib"] *= 2
        res = self.mod.compare(make_doc(), cand)
        self.assertTrue(res["ok"])
        self.assertAlmostEqual(res["metrics"]["wall_ms"]["ratio"], 3.0)
        self.assertFalse(res["metrics"]["wall_ms"]["improved"])
        for key in ("peak_anon_rss_mib", "peak_pss_mib"):
            self.assertAlmostEqual(res["metrics"][key]["ratio"], 2.0)
            self.assertFalse(res["metrics"][key]["improved"], key)
        same = self.mod.compare(make_doc(), make_doc())
        self.assertIsNone(same["metrics"]["ttve_ms"]["improved"])
        self.assertEqual(same["metrics"]["ttve_ms"]["ratio"], 1.0)
        base = make_doc()
        for t in base["trials"]:
            t["wasted_tokens"] = 0
        z = self.mod.compare(base, make_doc())
        self.assertIsNone(z["metrics"]["wasted_tokens"]["ratio"])
        self.assertIsNone(z["metrics"]["wasted_tokens"]["improved"])

    def test_compare_rejects_invalid_or_mismatched_inputs(self):
        bad = make_doc(); bad["trials"][0]["error_count"] = 3
        res = self.mod.compare(make_doc(), bad)
        self.assertFalse(res["ok"])
        self.assertTrue(any("candidate" in e for e in res["errors"]))
        res = self.mod.compare(make_doc(), make_doc(cache_state="C0"))
        self.assertFalse(res["ok"])
        self.assertTrue(any("cache_state mismatch" in e for e in res["errors"]))
        for key, val in (("commit", "b" * 40), ("toolchain", "leanprover/lean4:v4.35.0")):
            cand = make_doc()
            cand["provenance"][key] = val
            res = self.mod.compare(make_doc(), cand)
            self.assertFalse(res["ok"])
            self.assertTrue(any(f"{key} mismatch" in e for e in res["errors"]), key)

    def test_cli_validate_compare_and_fail_closed(self):
        with tempfile.TemporaryDirectory() as td:
            base = self._write(td, "base.json", make_doc())
            fast = make_doc()
            for t in fast["trials"]:
                t["ttve_ms"] /= 2
            cand = self._write(td, "cand.json", fast)
            for args in ((str(base),), ("--check", str(base))):
                r = self._run(*args)
                self.assertEqual(r.returncode, 0, r.stderr)
                self.assertIn("cache_state=C3", r.stdout)
            r = self._run("--check", str(base), "--candidate", str(cand), "--json")
            self.assertEqual(r.returncode, 0, r.stderr)
            cmp = json.loads(r.stdout)
            self.assertTrue(cmp["ok"])
            self.assertAlmostEqual(cmp["metrics"]["ttve_ms"]["ratio"], 0.5)
        mutations = {
            "error_count": lambda d: d["trials"][0].__setitem__("error_count", 1),
            "work_units": lambda d: d["trials"][0].__setitem__("work_units", 0),
            "cache_state": lambda d: d.pop("cache_state"),
        }
        for needle, mutate in mutations.items():
            with tempfile.TemporaryDirectory() as td:
                d = make_doc()
                mutate(d)
                r = self._run(str(self._write(td, "bad.json", d)))
                self.assertEqual(r.returncode, 1, needle)
                self.assertIn(needle, r.stderr)
        with tempfile.TemporaryDirectory() as td:
            base = self._write(td, "base.json", make_doc())
            cand = self._write(td, "cand.json", make_doc(cache_state="C1"))
            r = self._run(str(base), "--candidate", str(cand))
            self.assertEqual(r.returncode, 1)
            self.assertIn("cache_state mismatch", r.stderr)
            for name, val, needle in (("nan.json", "NaN", "non-finite"),
                                      ("inf.json", "1e309", "peak_anon_rss_mib")):
                bad = Path(td) / name
                bad.write_text(json.dumps(make_doc()).replace("1024.0", val), encoding="utf-8")
                r = self._run("--check", str(bad))
                self.assertEqual(r.returncode, 1, name)
                self.assertIn(needle, r.stderr, name)
        self.assertEqual(self._run("/nonexistent/receipt.json").returncode, 1)
        self.assertEqual(self._run().returncode, 2)


if __name__ == "__main__":
    unittest.main()
