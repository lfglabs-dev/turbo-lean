#!/usr/bin/env python3
"""Unit tests for scripts/scoreboard_v4.py."""
from __future__ import annotations

import os, sys, tempfile, unittest
from pathlib import Path

import scripts.scoreboard_v4 as sb


class ScoreboardV4Tests(unittest.TestCase):
    def test_percentiles_and_geomean(self) -> None:
        self.assertAlmostEqual(sb.percentile([10.0, 20.0, 30.0, 40.0, 50.0], 50), 30.0)
        self.assertAlmostEqual(sb.percentile([10.0, 20.0, 30.0, 40.0, 50.0], 95), 48.0)
        self.assertAlmostEqual(sb.geometric_mean([1.0, 4.0]), 2.0)
        with self.assertRaises(ValueError):
            sb.geometric_mean([1.0, 0.0])

    def test_isolated_env_and_lake_validation(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            env_tl = sb.build_isolated_env("turbo-lean", root)
            self.assertEqual(env_tl["TURBO_LEAN_NO_AUTO_PULL"], "1")
            for k in sb.REMOTE_CACHE_VARS:
                self.assertNotIn(k, env_tl)
            self.assertEqual(sb.build_isolated_env("slean-default", root)["SLEAN_PACK"], "1")
            self.assertEqual(sb.build_isolated_env("slean-olean", root)["SLEAN_PACK"], "0")
            with self.assertRaises(ValueError):
                sb.validate_real_lake(Path(sys.executable))

    def test_parse_telemetry_and_acceptance_and_wait4_rss(self) -> None:
        c, noop, dag, fb = sb.parse_build_telemetry(
            "turbo-lean",
            "[turbo-lean][profile] pre_native: cfg=20ms dag=310ms cov=0ms\nnoop_fastpath: true\ncompiled=3",
            "WARNING: sample fallback",
        )
        self.assertEqual((c, noop, dag, len(fb)), (3, True, 310.0, 1))
        c2, _, _, _ = sb.parse_build_telemetry("lake", "✔ [1/2] Built Foo.A\n✔ [2/2] Built Foo.B\n", "")
        self.assertEqual(c2, 2)
        c3, noop3, _, _ = sb.parse_build_telemetry("turbo-lean", "[turbo-lean] UP-TO-DATE Bat (206 modules, 6 ms)\n", "")
        self.assertEqual((c3, noop3), (0, True))
        c4, _, _, _ = sb.parse_build_telemetry("turbo-lean", "BUILT TARGET CONE foo (18 modules: 0 reused, 0 cached, 18 compiled in 450 ms)\n", "")
        self.assertEqual(c4, 18)
        c5, noop5, _, _ = sb.parse_build_telemetry("lake", "Build completed successfully (412 jobs).\n", "")
        self.assertEqual((c5, noop5), (0, True))
        with tempfile.TemporaryDirectory() as td:
            p = Path(td)
            m_fail = sb.run_timed_cmd(["/bin/false"], p, os.environ.copy(), "lake", "w", "s", 0)
            self.assertEqual(m_fail.official_acceptance, "failed")
            m_to = sb.run_timed_cmd(["/bin/sleep", "5"], p, os.environ.copy(), "lake", "w", "s", 0, timeout_s=1)
            self.assertEqual(m_to.exit_code, 124)

    def test_synthetic_generators_and_edits(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            for kind in ("synth_diamond", "synth_wide", "synth_deep", "synth_shared_import", "lean_bench", "plugin_heavy"):
                p = Path(td) / kind
                lib, mid_rel, leaf_rel = sb.generate_synthetic_project(kind, p)
                self.assertEqual(lib, "Synth")
                self.assertNotEqual(mid_rel, leaf_rel)
                edited, orig = sb.apply_unseen_edit(p, mid_rel, leaf_rel, "edit_private", 0)
                self.assertEqual(edited, p / mid_rel)
                self.assertIn("sb_priv_0", edited.read_text())
                edited.write_text(orig)


if __name__ == "__main__":
    unittest.main()
