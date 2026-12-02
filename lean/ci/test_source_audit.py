#!/usr/bin/env python3
"""Regression tests for the lexical source-audit gate, not Lean proofs."""
import json
import pathlib
import shutil
import subprocess
import sys
import tempfile
import unittest

SCANNER = pathlib.Path(__file__).with_name("source_audit.py")

class SourceAuditTests(unittest.TestCase):
    def audit(self, snippet, audit_name="MarkedReceivingIntegrationAudit.lean"):
        with tempfile.TemporaryDirectory() as work:
            root = pathlib.Path(work)
            ci = root / "lean/ci"
            ci.mkdir(parents=True)
            shutil.copyfile(SCANNER, ci / SCANNER.name)
            frontier = root / "lean/Brent/Paper2/Nonlinear/MarkedReceivingFrontier.lean"
            frontier.parent.mkdir(parents=True)
            frontier.write_text("theorem frontier : True := True.intro\n")
            (root / "lean/Brent/Paper2/DPS48Closure.lean").write_text(
                "import Brent.Paper2.Nonlinear.MarkedReceivingFrontier\n")
            (root / "lean/Brent.lean").write_text(
                "import Brent.Paper2.Nonlinear.MarkedReceivingFrontier\n")
            (root / "lean" / audit_name).write_text(snippet)
            subprocess.run(["git", "init", "-q"], cwd=root, check=True)
            subprocess.run(["git", "add", "lean"], cwd=root, check=True)
            subprocess.run(["git", "-c", "user.name=Audit Test", "-c",
                            "user.email=audit@example.invalid", "commit", "-qm", "fixture"],
                           cwd=root, check=True)
            receipt = root / "receipt.json"
            result = subprocess.run([sys.executable, str(ci / SCANNER.name),
                                     str(receipt), "--strict"],
                                    cwd=root, capture_output=True, text=True)
            return result.returncode, json.loads(receipt.read_text())

    def test_queries_and_comments_are_not_declarations(self):
        code, report = self.audit(
            "#print axioms frontier\n  #print\taxioms frontier\n"
            "/- axiom fake : True /- sorry -/ -/\n-- admit\n")
        self.assertEqual(code, 0)
        self.assertEqual(report["blocking_candidates"], [])
        self.assertEqual(len(report["axiom_query_commands"]), 2)

    def test_real_placeholders_and_axioms_are_rejected(self):
        for snippet in ["axiom fake : True\n", "theorem bad : True := by sorry\n",
                        "theorem bad : True := by admit\n",
                        "theorem bad : True := sorryAx True false\n"]:
            with self.subTest(snippet=snippet):
                code, report = self.audit("#print axioms frontier\n" + snippet)
                self.assertEqual(code, 1)
                self.assertEqual(len(report["blocking_candidates"]), 1)

    def test_production_collector_field_is_not_an_axiom_declaration(self):
        snippet = "  for dependency in state.axioms do\n"
        for name in ["BrentAxiomAudit.lean", "GraphCoordinateAxiomAudit.lean",
                     "FormalSliceGeometryAxiomAudit.lean",
                     "ResidualOperatorAxiomAudit.lean", "SpectralGraphReductionAxiomAudit.lean",
                     "SpectralDescentAxiomAudit.lean"]:
            with self.subTest(audit=name):
                code, report = self.audit(snippet, name)
                self.assertEqual(code, 0)
                self.assertEqual(report["blocking_candidates"], [])
                code, _ = self.audit(snippet + "axiom fake : True\n", name)
                self.assertEqual(code, 1)
        code, _ = self.audit(snippet)
        self.assertEqual(code, 1)

if __name__ == "__main__":
    unittest.main()
