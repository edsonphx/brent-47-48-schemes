#!/usr/bin/env python3
"""Fixtures for the advisory inventory, not kernel verification."""
import unittest
from proof_risks import scan


class ProofRiskTests(unittest.TestCase):
    def rules(self, source):
        return [(f['rule'], f['line']) for f in scan('lean/Fixture.lean', source)]

    def test_sum_swap(self):
        self.assertEqual(self.rules('  rw [Finset.sum_comm]\n'), [('bare-sum-comm-rewrite', 1)])
        self.assertEqual(self.rules('  exact Finset.sum_comm\n  rw [Finset.sum_comm (s := s)]\n'), [])

    def test_multiline_flip(self):
        self.assertEqual(self.rules('open PhysicalSource\n  simp only [next,\n    flip, h]\n'), [('ambiguous-physical-flip', 3)])
        self.assertEqual(self.rules('open PhysicalSource\n  simp [PhysicalSource.flip, flip_twice]\n'), [])
        self.assertEqual(self.rules('  simp [flip]\n'), [])

    def test_mathlib_names(self):
        self.assertEqual(self.rules('import Mathlib.LinearAlgebra.Matrix.Basic\n  rw [Matrix.map_transpose]\n'),
                         [('old-matrix-basic-import', 1), ('old-matrix-transpose-name', 2)])
        self.assertEqual(self.rules('import Mathlib.Data.Matrix.Basic\n  rw [Matrix.transpose_map]\n'), [])

    def test_prime_proofs(self):
        self.assertEqual(self.rules('local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩\n'), [('large-prime-decide', 1)])
        self.assertEqual(self.rules('local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩\nlocal instance : Fact (Nat.Prime 3) := ⟨by decide⟩\n'), [])

    def test_doc_attachment(self):
        self.assertEqual(self.rules('/-- Lemma. -/\nset_option maxRecDepth 100000 in\ntheorem t : True := True.intro\n'), [('doc-before-nondeclaration', 1)])
        self.assertEqual(self.rules('set_option maxRecDepth 100000 in\n/-- Lemma. -/\ntheorem t : True := True.intro\n/-! Overview. -/\nnamespace Foo\n'), [])

    def test_comments_and_strings(self):
        self.assertEqual(self.rules('open PhysicalSource\n/- rw [Finset.sum_comm] /- simp [flip] -/ -/\n-- rw [Matrix.map_transpose]\n#eval "simp [flip]"\n'), [])
        self.assertEqual(self.rules('/- /-- text -/ set_option x true -/\n'), [])

    def test_reports_exact_location(self):
        self.assertEqual(scan('lean/A.lean', '-- lead\n  rw [Finset.sum_comm]\n')[0]['path'], 'lean/A.lean')
        self.assertEqual(self.rules('-- lead\n  rw [Finset.sum_comm]\n'), [('bare-sum-comm-rewrite', 2)])


if __name__ == '__main__':
    unittest.main()
