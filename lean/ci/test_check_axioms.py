"""Regression checks for the exact-name, fail-closed axiom receipt gate."""
import pathlib
import subprocess
import sys
import tempfile
import unittest


class AxiomReceiptTests(unittest.TestCase):
    def check_receipts(self, declarations, log, accepted):
        with tempfile.TemporaryDirectory() as directory:
            root = pathlib.Path(directory)
            module = root / "Audit.lean"
            receipt = root / "audit.log"
            module.write_text("".join(f"#print axioms {name}\n" for name in declarations))
            receipt.write_text(log)
            result = subprocess.run(
                [sys.executable, str(pathlib.Path(__file__).with_name("check_axioms.py")),
                 str(module), str(receipt)],
                text=True, capture_output=True,
            )
            self.assertEqual(result.returncode == 0, accepted, result.stdout + result.stderr)

    def test_apostrophe_in_name(self):
        self.check_receipts(
            ["Formal.X_ne_zero'", "Formal.splitFun"],
            "'Formal.X_ne_zero'' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
            "'Formal.splitFun' does not depend on any axioms\n", True)

    def test_real_name_with_trailing_apostrophe(self):
        self.check_receipts(["Brent.coeff_zero_eq'"],
            "'Brent.coeff_zero_eq'' depends on axioms: [propext, Classical.choice, Quot.sound]\n", True)

    def test_real_name_with_internal_apostrophe(self):
        self.check_receipts(["Brent.constantCoeff_eq_zero_of_mk'_mem"],
            "'Brent.constantCoeff_eq_zero_of_mk'_mem' depends on axioms: [propext, Classical.choice, Quot.sound]\n", True)

    def test_truncated_real_name_rejected(self):
        self.check_receipts(["Brent.constantCoeff_eq_zero_of_mk'_mem"],
            "'_mem' depends on axioms: [propext, Classical.choice, Quot.sound]\n", False)

    def test_multiline_receipt(self):
        self.check_receipts(["Formal.dimension"],
            "'Formal.dimension' depends on axioms:\n[propext,\n Classical.choice, Quot.sound]\n", True)

    def test_unapproved_axiom_rejected(self):
        self.check_receipts(["Formal.X_ne_zero'"],
            "'Formal.X_ne_zero'' depends on axioms: [propext, Unproved.assumption]\n", False)

    def test_missing_receipt_rejected(self):
        self.check_receipts(["Formal.dimension", "Formal.height"],
            "'Formal.dimension' depends on axioms: [propext]\n", False)

    def test_unexpected_receipt_rejected(self):
        self.check_receipts(["Formal.dimension"],
            "'Formal.height' depends on axioms: [propext]\n", False)

    def test_duplicate_receipt_rejected(self):
        self.check_receipts(["Formal.dimension"],
            "'Formal.dimension' depends on axioms: [propext]\n"
            "'Formal.dimension' depends on axioms: [propext]\n", False)


if __name__ == "__main__":
    unittest.main()
