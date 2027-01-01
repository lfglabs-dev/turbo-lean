#!/usr/bin/env python3
"""Unit tests for `plugins/bitvec_distill_plugin.py` (TL-06 / T-A1)."""
from __future__ import annotations

import json
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PLUGIN = ROOT / "plugins" / "bitvec_distill_plugin.py"
sys.path.insert(0, str(ROOT / "plugins"))
import bitvec_distill_plugin as mod  # noqa: E402


class BitvecDistillPluginTests(unittest.TestCase):
    def test_ground_and_small_finite_distill_to_decide_never_native_or_bv_decide(self) -> None:
        r1 = mod.handle_req({
            "stmt_src": ": (BitVec.ofNat 32 0x1234 ^^^ BitVec.ofNat 32 0x1234) = 0#32",
            "body_src": "by simp [BitVec.xor_self]",
            "available_constants": ["BitVec.xor_self"],
            "budget_ms": 25,
        })
        self.assertEqual(r1["kind"], "rewritten_proof")
        self.assertEqual(r1["new_body_src"], "by decide")
        self.assertEqual(r1["accelerator_name"], "plugin:bitvec-distill")

        r2 = mod.handle_req({
            "stmt_src": "(x : BitVec 8) : (x ^^^ x) = 0#8",
            "body_src": "by aesop",
            "available_constants": [],
            "budget_ms": 25,
        })
        self.assertEqual(r2["new_body_src"], "by decide")

        for r in (r1, r2):
            self.assertNotIn("bv_decide", r["new_body_src"])
            self.assertNotIn("native_decide", r["new_body_src"])

    def test_linear_arithmetic_distills_to_omega_and_bitwise_scopes_simp_only(self) -> None:
        r_lin = mod.handle_req({
            "stmt_src": "(a b : Nat) (h : a < b) : a + 1 ≤ b",
            "body_src": "by simp_all; aesop",
            "available_constants": ["Nat.succ_le_of_lt"],
            "budget_ms": 20,
        })
        self.assertEqual(r_lin["kind"], "rewritten_proof")
        self.assertEqual(r_lin["new_body_src"], "by omega")

        r_simp = mod.handle_req({
            "stmt_src": "(x y : BitVec 64) : (x &&& y) ^^^ 0#64 = x &&& y",
            "body_src": "by rw [BitVec.xor_zero]; simp <;> decide",
            "available_constants": [
                "BitVec.xor_zero",
                "BitVec.and_comm",
                "String.length_append",
                "BitVec.mul_comm",
            ],
            "budget_ms": 20,
        })
        self.assertEqual(r_simp["kind"], "rewritten_proof")
        self.assertEqual(r_simp["new_body_src"], "by simp only [BitVec.xor_zero, BitVec.and_comm] <;> decide")

    def test_counterexample_shift_and_intmin_with_true_controls(self) -> None:
        cex_shift = mod.handle_req({
            "stmt_src": "(x : BitVec 32) (k : Nat) : ((x <<< k) >>> k) = x",
            "body_src": "by simp",
            "available_constants": [],
        })
        self.assertEqual(cex_shift["kind"], "counterexample_found")
        self.assertEqual(cex_shift["suggested_hypothesis"], "k < 32")

        guarded_shift = mod.handle_req({
            "stmt_src": "(x : BitVec 32) (k : Nat) (hk : k < 32) : ((x <<< k) >>> k) = x",
            "body_src": "by simp [BitVec.ushiftLeft]",
            "available_constants": ["BitVec.ushiftLeft_eq", "BitVec.ushiftRight_eq"],
        })
        self.assertNotEqual(guarded_shift.get("kind"), "counterexample_found")

        cex_min = mod.handle_req({
            "stmt_src": "(x : BitVec 8) : (((if (x &&& 128#8) != 0#8 then 0#8 - x else x) &&& 128#8) == 0#8) = true",
            "body_src": "by simp",
            "available_constants": [],
        })
        self.assertEqual(cex_min["kind"], "counterexample_found")
        self.assertEqual(cex_min["suggested_hypothesis"], "x != 128#8")

        guarded_min = mod.handle_req({
            "stmt_src": "(x : BitVec 8) (hx : x != 128#8) : (((if (x &&& 128#8) != 0#8 then 0#8 - x else x) &&& 128#8) == 0#8) = true",
            "body_src": "by aesop",
            "available_constants": [],
        })
        self.assertEqual(guarded_min["kind"], "rewritten_proof")
        self.assertEqual(guarded_min["new_body_src"], "by decide")

    def test_fail_closed_invalid_and_already_minimal_inputs_and_cli_jsonl(self) -> None:
        for bad in (
            None,
            [],
            {"stmt_src": 1, "body_src": "by simp"},
            {"stmt_src": "x", "body_src": "by simp", "budget_ms": True},
            {"stmt_src": "x", "body_src": "by simp", "budget_ms": 0},
            {"stmt_src": "(x : BitVec 8) : x = x", "body_src": "by decide", "available_constants": []},
            {"stmt_src": "(x : BitVec 8) : x = x", "body_src": "by simp", "available_constants": [1]},
        ):
            self.assertEqual(mod.handle_req(bad), {}, f"expected empty for {bad!r}")

        proc = subprocess.run(
            [sys.executable, str(PLUGIN)],
            input='not json\n{"stmt_src":"(x : Fin 16) : x = x","body_src":"by simp","available_constants":[]}\n',
            text=True,
            capture_output=True,
            check=True,
        )
        lines = proc.stdout.strip().splitlines()
        self.assertEqual(len(lines), 2)
        self.assertEqual(json.loads(lines[0]), {})
        self.assertEqual(json.loads(lines[1])["new_body_src"], "by decide")


if __name__ == "__main__":
    unittest.main(verbosity=2)
