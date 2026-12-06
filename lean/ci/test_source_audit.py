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
    def audit(self, snippet, audit_name="MarkedReceivingIntegrationAudit.lean",
              *, production=False, development_roots=True, brent_root=True,
              extra_sources=None):
        with tempfile.TemporaryDirectory() as work:
            root = pathlib.Path(work)
            ci = root / "lean/ci"
            ci.mkdir(parents=True)
            shutil.copyfile(SCANNER, ci / SCANNER.name)
            if development_roots:
                frontier = root / "lean/Brent/Paper2/Nonlinear/MarkedReceivingFrontier.lean"
                frontier.parent.mkdir(parents=True)
                frontier.write_text("theorem frontier : True := True.intro\n")
                (root / "lean/Brent/Paper2/DPS48Closure.lean").write_text(
                    "import Brent.Paper2.Nonlinear.MarkedReceivingFrontier\n")
            if brent_root:
                (root / "lean/Brent.lean").write_text(
                    "import Brent.Paper2.Nonlinear.MarkedReceivingFrontier\n"
                    if development_roots else
                    "theorem production_base : True := True.intro\n")
            (root / "lean" / audit_name).write_text(snippet)
            for name, content in (extra_sources or {}).items():
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(content)
            subprocess.run(["git", "init", "-q"], cwd=root, check=True)
            subprocess.run(["git", "add", "lean"], cwd=root, check=True)
            subprocess.run(["git", "-c", "user.name=Audit Test", "-c",
                            "user.email=audit@example.invalid", "commit", "-qm", "fixture"],
                           cwd=root, check=True)
            receipt = root / "receipt.json"
            command = [sys.executable, str(ci / SCANNER.name), str(receipt), "--strict"]
            if production:
                command.append("--production")
            result = subprocess.run(command, cwd=root, capture_output=True, text=True)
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
        for name in ["AnchorRankAxiomAudit.lean", "BrentAxiomAudit.lean",
                     "GraphCoordinateAxiomAudit.lean",
                     "FormalCoordinateFoundationsAudit.lean",
                     "LocalGeometryFoundationsAxiomAudit.lean", "GermFamilyAudit.lean",
                     "FormalSliceGeometryAxiomAudit.lean",
                     "ResidualOperatorAxiomAudit.lean", "SpectralGraphReductionAxiomAudit.lean",
                     "SpectralDescentAxiomAudit.lean", "MatrixCertificateAudit.lean",
                     "WeightedReferenceMinorsAudit.lean"]:
            with self.subTest(audit=name):
                code, report = self.audit(snippet, name)
                self.assertEqual(code, 0)
                self.assertEqual(report["blocking_candidates"], [])
                code, _ = self.audit(snippet + "axiom fake : True\n", name)
                self.assertEqual(code, 1)
        code, _ = self.audit(snippet)
        self.assertEqual(code, 1)


    def test_production_requires_only_its_existing_root(self):
        code, report = self.audit("", production=True, development_roots=False)
        self.assertEqual(code, 0)
        self.assertEqual(report["root_profile"], "production")
        self.assertEqual(report["required_roots"], ["Brent"])
        self.assertEqual(set(report["closures"]), {"Brent"})

    def test_development_still_requires_both_development_roots(self):
        code, report = self.audit("", development_roots=False)
        self.assertEqual(code, 1)
        self.assertEqual(report["root_profile"], "development")
        self.assertEqual(report["required_roots"],
                         ["Brent", "Brent.Paper2.Nonlinear.MarkedReceivingFrontier",
                          "Brent.Paper2.DPS48Closure"])

    def test_production_still_requires_brent(self):
        code, _ = self.audit("", production=True, brent_root=False)
        self.assertEqual(code, 1)

    def test_production_rejects_placeholders_and_axioms_outside_its_closure(self):
        for snippet in ["axiom fake : True\n", "theorem bad : True := by sorry\n",
                        "theorem bad : True := by admit\n",
                        "theorem bad : True := sorryAx True false\n"]:
            with self.subTest(snippet=snippet):
                code, report = self.audit(
                    "", production=True, development_roots=False,
                    extra_sources={"lean/Outside.lean": snippet})
                self.assertEqual(code, 1)
                self.assertEqual(len(report["blocking_candidates"]), 1)
                self.assertEqual(report["blocking_candidates"][0][0], "lean/Outside.lean")
                self.assertIn("Outside", report["outside_closure"]["Brent"])

    def test_production_rejects_missing_imports_outside_its_closure(self):
        code, report = self.audit(
            "", production=True, development_roots=False,
            extra_sources={"lean/Outside.lean": "import Brent.Missing\n"})
        self.assertEqual(code, 1)
        self.assertEqual(report["missing_project_imports"],
                         [["Outside", "Brent.Missing"]])

    def test_production_rejects_cycles_outside_its_closure(self):
        code, report = self.audit(
            "", production=True, development_roots=False,
            extra_sources={"lean/OutsideA.lean": "import OutsideB\n",
                           "lean/OutsideB.lean": "import OutsideA\n"})
        self.assertEqual(code, 1)
        self.assertTrue(report["cycles"])

    def test_new_collectors_exempt_only_the_exact_field_token(self):
        names = ["FormalCoordinateFoundationsAudit.lean",
                 "LocalGeometryFoundationsAxiomAudit.lean", "GermFamilyAudit.lean",
                 "MatrixCertificateAudit.lean", "WeightedReferenceMinorsAudit.lean"]
        for name in names:
            with self.subTest(audit=name):
                code, report = self.audit(
                    "  for dependency in state.axioms do\n", name,
                    production=True, development_roots=False)
                self.assertEqual(code, 0)
                self.assertEqual(report["blocking_candidates"], [])
                for suffix in ["axiom fake : True\n", "theorem bad : True := by sorry\n"]:
                    code, _ = self.audit(
                        "  for dependency in state.axioms do\n" + suffix, name,
                        production=True, development_roots=False)
                    self.assertEqual(code, 1)
                code, _ = self.audit(
                    "for dependency in state.axioms do axiom fake : True\n", name,
                    production=True, development_roots=False)
                self.assertEqual(code, 1)

if __name__ == "__main__":
    unittest.main()
