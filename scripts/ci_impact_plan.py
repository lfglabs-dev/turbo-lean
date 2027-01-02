#!/usr/bin/env python3
"""Conservative CI impact planning over immutable Git trees (stdlib only).

Digests include the entire tracked non-documentation input closure, including
toolchain, lockfiles, workflows and suite drivers. They are receipt identities,
not authorization to trust receipts from an untrusted PR cache.
"""
import argparse
import hashlib
import json
import os
import subprocess
import tempfile
import tomllib
import unittest
from pathlib import Path

from pr_triage import IMPLICIT_PROTECTED_PATHS, path_glob_match


def git(*args):
    return subprocess.check_output(["git", *args])


def is_doc(path):
    return path == "README.md" or (
        path.startswith(("docs/", "roadmap/")) and path.endswith(".md")
    )


def classify(paths, event="pull_request", ref="", tcb_globs=None):
    force = event in {"workflow_dispatch", "schedule"} or (
        event == "push" and ref in {"main", "refs/heads/main"}
    )
    domains = dict.fromkeys(
        ("ci_scripts", "rust_cli", "lean_turbo", "con_leche_kernel", "c_abi_runtime"),
        False,
    )
    full = force
    for p in paths:
        if is_doc(p):
            continue
        if p.startswith(("scripts/", ".github/")):
            domains["ci_scripts"] = True
            full = True
        elif p.startswith("crates/turbo-lean/src/") and p.endswith("cli.rs"):
            domains["rust_cli"] = True
        elif p == "lean/TurboLean/PolicyGates.lean":
            domains["lean_turbo"] = True
            full = True
        elif p.startswith("lean/TurboLean/"):
            domains["lean_turbo"] = True
        elif p.startswith("verification/con-leche-bridge/"):
            domains["con_leche_kernel"] = True
            full = True
        elif p.startswith("verification/"):
            domains["con_leche_kernel"] = True
            full = True
        elif p in {
            "crates/turbo-lean/src/kernel.rs",
            "crates/turbo-lean/src/receipt.rs",
            "crates/turbo-lean/tests/pluggable_kernel_cli.rs",
            "crates/turbo-lean/tests/m2_con_leche_model_contract.rs",
        }:
            domains["con_leche_kernel"] = True
            domains["c_abi_runtime"] = True
            full = True
        elif p in {"lean/lean-toolchain", "lean/lakefile.lean", "lean/lake-manifest.json"}:
            domains["lean_turbo"] = True
            full = True
        elif p.startswith(("runtime/", "crates/", "plugins/")):
            domains["c_abi_runtime"] = True
            full = True
        else:
            # Unknown inputs, manifests, dependencies and policy fail closed.
            full = True
    docs = bool(paths) and all(map(is_doc, paths))
    # EXP-ARM01: derive `tier:spec-or-tcb-delta` from the changed paths themselves
    # (never PR label metadata, which races `opened`); no glob set fails closed.
    globs = IMPLICIT_PROTECTED_PATHS if tcb_globs is None else tcb_globs
    return dict(
        domains,
        docs_only=docs,
        force_full=force,
        run_lean_build=force or not docs,
        run_conformance_full=full,
        is_tcb_delta=force or any(not is_doc(p) and any(path_glob_match(g, p) for g in globs) for p in paths),
    )


def protected_path_globs(base):
    """Implicit protected paths + trusted base-tree `[verify] protected_paths` (git show)."""
    globs = list(IMPLICIT_PROTECTED_PATHS)
    try:
        extra = tomllib.loads(git("show", f"{base}:turbo-lean.toml").decode("utf-8"))["verify"]["protected_paths"]
        if isinstance(extra, list) and all(isinstance(v, str) for v in extra):
            globs.extend(extra)
    except Exception:
        pass  # missing/invalid policy file: the implicit protected set still applies
    return tuple(globs)


def digest_records(records):
    h = hashlib.sha256(b"turbo-lean-ci-impact-v1\0")
    for record in sorted(records):
        h.update(len(record).to_bytes(8, "big"))
        h.update(record)
    return h.hexdigest()


def tree_digest(head):
    # Git blob identities transitively include contents; tree records also bind
    # file modes, paths and submodule commits. No checkout-dependent reads.
    records = git("ls-tree", "-rz", "--full-tree", head).split(b"\0")
    return digest_records(
        r
        for r in records
        if r and not is_doc(r.split(b"\t", 1)[1].decode("utf-8", "surrogateescape"))
    )


def plan_trees(base, head, event, ref):
    # Include both sides of renames so moving code into docs cannot hide it.
    paths = [
        p.decode("utf-8", "surrogateescape")
        for p in git("diff", "--name-only", "--no-renames", "-z", base, head).split(b"\0")
        if p
    ]
    plan = classify(paths, event, ref, tcb_globs=protected_path_globs(base))
    plan["impact_digest"] = tree_digest(head)
    plan["base_impact_digest"] = tree_digest(base)
    plan["inputs_unchanged"] = plan["impact_digest"] == plan["base_impact_digest"]
    # A path-based docs-only decision must also agree with immutable-tree
    # content identity. This is an impact gate, not a successful-build receipt.
    plan["run_lean_build"] = (
        plan["force_full"] or not plan["docs_only"] or not plan["inputs_unchanged"]
    )
    return plan, paths


class Tests(unittest.TestCase):
    def test_docs(self):
        p = classify(["README.md"])
        self.assertTrue(p["docs_only"])
        self.assertFalse(p["run_lean_build"])
        self.assertFalse(p["run_conformance_full"])
        for path in ("AGENTS.md", "docs/tool.py", "unknown.file"):
            self.assertFalse(classify([path])["docs_only"])
            self.assertTrue(classify([path])["run_conformance_full"])

    def test_domains(self):
        pc = classify(["verification/con-leche-bridge/ConLecheBridge/Soundness.lean"])
        for k in ("con_leche_kernel", "run_lean_build", "run_conformance_full"):
            self.assertTrue(pc[k])
        self.assertFalse(pc["lean_turbo"])

        ppg = classify(["lean/TurboLean/PolicyGates.lean"])
        for k in ("lean_turbo", "run_lean_build", "run_conformance_full"):
            self.assertTrue(ppg[k])

        for path in (
            "crates/turbo-lean/src/kernel.rs",
            "crates/turbo-lean/src/receipt.rs",
            "crates/turbo-lean/tests/m2_con_leche_model_contract.rs",
        ):
            pk = classify([path])
            for k in ("con_leche_kernel", "c_abi_runtime", "run_lean_build", "run_conformance_full"):
                self.assertTrue(pk[k], (path, k))

        for path in ("lean/lean-toolchain", "lean/lakefile.lean", "lean/lake-manifest.json"):
            pb = classify([path])
            for k in ("lean_turbo", "run_lean_build", "run_conformance_full"):
                self.assertTrue(pb[k], (path, k))
            self.assertFalse(pb["con_leche_kernel"])

        pp = classify(["plugins/verity_yul_plugin.py"])
        for k in ("c_abi_runtime", "run_lean_build", "run_conformance_full"):
            self.assertTrue(pp[k])

    def test_con_leche_bridge_triggers(self):
        job = ("con_leche_kernel", "ci_scripts", "force_full")
        for path in (
            "verification/con-leche-bridge/lakefile.toml",
            "verification/con-leche-bridge/lean-toolchain",
            "crates/turbo-lean/src/kernel.rs",
            "scripts/check_con_leche_bridge_sync.py",
            ".github/workflows/roadmap-conformance.yml",
        ):
            p = classify([path])
            self.assertTrue(p["run_lean_build"] and any(p[k] for k in job), path)
        for path in (
            "README.md",
            "docs/TRUSTED_BASE.md",
            "crates/turbo-lean/src/cli.rs",
            "crates/turbo-lean/src/mcp.rs",
            "lean/TurboLean/Reflection.lean",
        ):
            p = classify([path])
            self.assertFalse(p["run_lean_build"] and any(p[k] for k in job), path)

    def test_tcb_delta(self):
        # EXP-ARM01: diff-derived `tier:spec-or-tcb-delta`; no PR labels involved.
        for path, globs, want in (
            ("Cargo.lock", None, True), (".github/workflows/ci.yml", None, True),
            ("README.md", None, False),
            ("crates/turbo-lean/src/cli.rs", None, False),  # mechanical on the implicit set
            ("crates/turbo-lean/src/cli.rs", ("crates/**",), True),  # policy globs extend it
            ("lean/TurboLean/PolicyGates.lean", ("lean/TurboLean/PolicyGates.lean",), True),
            ("crates/turbo-lean/src/cli.rs", (), False),  # explicit empty set is honored
        ):
            self.assertEqual(classify([path], tcb_globs=globs)["is_tcb_delta"], want, (path, globs))

    def test_cli(self):
        p = classify(["crates/turbo-lean/src/cli.rs"])
        self.assertTrue(p["rust_cli"])
        self.assertTrue(p["run_lean_build"])
        self.assertFalse(p["run_conformance_full"])

    def test_forced(self):
        for event, ref in (
            ("push", "refs/heads/main"),
            ("workflow_dispatch", ""),
            ("schedule", ""),
        ):
            p = classify(["README.md"], event, ref)
            for k in ("force_full", "run_lean_build", "run_conformance_full"):
                self.assertTrue(p[k])

    def test_mixed_and_empty(self):
        self.assertFalse(classify(["README.md", "Cargo.lock"])["docs_only"])
        self.assertTrue(classify([])["run_lean_build"])

    def test_digest(self):
        self.assertEqual(digest_records([b"b", b"a"]), digest_records([b"a", b"b"]))
        self.assertNotEqual(digest_records([b"a", b"bc"]), digest_records([b"ab", b"c"]))
        self.assertNotEqual(digest_records([b"a"]), digest_records([b"b"]))

    def test_repository_history(self):
        # Exercise the CLI against real immutable trees, including deletions,
        # mode changes and documentation renames across the impact boundary.
        script = str(Path(__file__).resolve())
        with tempfile.TemporaryDirectory(prefix="ci-impact-") as directory:
            root = Path(directory)

            def command(*args):
                return subprocess.check_output(args, cwd=root, stderr=subprocess.PIPE).decode().strip()

            def commit():
                command("git", "add", "-A")
                command(
                    "git",
                    "-c",
                    "user.name=Planner Test",
                    "-c",
                    "user.email=planner@example.invalid",
                    "-c",
                    "commit.gpgsign=false",
                    "commit",
                    "-qm",
                    "fixture",
                )
                return command("git", "rev-parse", "HEAD")

            def plan(base, head="HEAD", *extra):
                output = root / "outputs"
                result = json.loads(
                    command(
                        "python3",
                        script,
                        "--base",
                        base,
                        "--head",
                        head,
                        "--event",
                        "pull_request",
                        "--ref",
                        "",
                        "--github-output",
                        str(output),
                        *extra,
                    )
                )
                self.assertIn("impact_digest=" + result["impact_digest"], output.read_text())
                output.unlink()
                return result

            command("git", "init", "-q")
            (root / "README.md").write_text("original docs\n")
            (root / "Cargo.lock").write_text("original lock\n")
            (root / "turbo-lean.toml").write_text('[verify]\nprotected_paths = ["vault.rs"]\n')
            base = commit()
            original = plan(base)
            (root / "README.md").write_text("revised docs\n")
            docs = commit()
            doc_plan = plan(base)
            self.assertTrue(doc_plan["docs_only"])
            self.assertFalse(doc_plan["run_lean_build"])
            self.assertEqual(original["impact_digest"], doc_plan["impact_digest"])
            self.assertTrue(doc_plan["inputs_unchanged"])
            # Working-tree edits must not contaminate a committed-tree receipt.
            (root / "Cargo.lock").write_text("changed lock\n")
            self.assertEqual(plan(base)["impact_digest"], doc_plan["impact_digest"])
            changed = commit()
            self.assertNotEqual(plan(docs)["impact_digest"], doc_plan["impact_digest"])
            self.assertTrue(plan(docs)["run_conformance_full"])
            self.assertFalse(plan(docs)["inputs_unchanged"])
            (root / "Cargo.lock").chmod(0o755)
            mode = commit()
            self.assertNotEqual(plan(changed)["impact_digest"], plan(docs, changed)["impact_digest"])
            (root / "Cargo.lock").unlink()
            commit()
            self.assertEqual(plan(mode)["changed_files"], ["Cargo.lock"])
            self.assertTrue(plan(mode)["run_conformance_full"])
            before_rename = command("git", "rev-parse", "HEAD")
            (root / "README.md").rename(root / "policy.txt")
            commit()
            renamed = plan(before_rename)
            self.assertEqual(renamed["changed_files"], ["README.md", "policy.txt"])
            self.assertTrue(renamed["run_conformance_full"])
            (root / "vault.rs").write_text("tcb\n")
            vault = commit()
            self.assertTrue(plan(before_rename, vault)["is_tcb_delta"])
            (root / "plain.rs").write_text("mech\n")
            self.assertFalse(plan(vault, commit())["is_tcb_delta"])
            # Security: base policy is trusted; a head that strips it cannot un-protect.
            (root / "turbo-lean.toml").write_text("[verify]\nprotected_paths = []\n")
            stripped = commit()
            self.assertTrue(plan(before_rename, stripped)["is_tcb_delta"])
            for event in ("workflow_dispatch", "schedule"):
                forced = plan(base, docs, "--event", event)
                self.assertTrue(forced["force_full"])
                self.assertTrue(forced["run_lean_build"])
            checked = json.loads(command("python3", script, "--check", "--base", base))
            self.assertEqual(checked["base"], base)
            checked_default = json.loads(command("python3", script, "--check"))
            self.assertEqual(checked_default["head"], command("git", "rev-parse", "HEAD"))


def verify_plan_invariants(plan):
    for key in ("impact_digest", "base_impact_digest"):
        digest = plan.get(key, "")
        if not (isinstance(digest, str) and len(digest) == 64):
            raise AssertionError(f"invalid {key}: {digest!r}")
    expected_build = (
        plan["force_full"] or not plan["docs_only"] or not plan["inputs_unchanged"]
    )
    if plan["run_lean_build"] != expected_build:
        raise AssertionError(f"run_lean_build mismatch: {plan}")
    if plan["force_full"] and not (plan["run_lean_build"] and plan["run_conformance_full"]):
        raise AssertionError(f"force_full invariant failed: {plan}")
    if not isinstance(plan.get("is_tcb_delta"), bool):
        raise AssertionError(f"missing is_tcb_delta decision: {plan}")


def resolve_default_base():
    for candidate in ("origin/main", "main", "HEAD"):
        try:
            return subprocess.check_output(
                ["git", "rev-parse", "--verify", "-q", candidate + "^{commit}"],
                stderr=subprocess.DEVNULL,
            ).decode().strip()
        except subprocess.CalledProcessError:
            continue
    raise SystemExit("unable to resolve default base commit for --check")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--base")
    ap.add_argument("--head", default="HEAD")
    ap.add_argument("--event", default=os.getenv("GITHUB_EVENT_NAME", "pull_request"))
    ap.add_argument("--ref", default=os.getenv("GITHUB_REF", ""))
    ap.add_argument("--github-output", default=os.getenv("GITHUB_OUTPUT"))
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args()
    if args.self_test:
        result = unittest.TextTestRunner(verbosity=2).run(
            unittest.defaultTestLoader.loadTestsFromTestCase(Tests)
        )
        return 0 if result.wasSuccessful() else 1
    if not args.base and not args.check:
        ap.error("--base is required unless --self-test or --check is used")
    base = (
        git("rev-parse", "--verify", args.base + "^{commit}").decode().strip()
        if args.base
        else resolve_default_base()
    )
    head = git("rev-parse", "--verify", args.head + "^{commit}").decode().strip()
    plan, paths = plan_trees(base, head, args.event, args.ref)
    if args.check:
        verify_plan_invariants(plan)
    print(json.dumps(dict(plan, base=base, head=head, changed_files=paths), sort_keys=True))
    if args.github_output:
        with open(args.github_output, "a", encoding="utf-8") as out:
            for key, value in plan.items():
                out.write(f"{key}={str(value).lower()}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
