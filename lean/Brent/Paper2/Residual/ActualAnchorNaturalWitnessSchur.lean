import Brent.Paper2.Residual.ActualAnchorNaturalWitnessBorderCast

/-! The original witness row pairing is supported at three positions.
Its scalar Schur value follows from the unchanged support, residue, and
corner certificates in the same residue ring. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate

open scoped BigOperators

set_option maxRecDepth 16384 in
theorem natural_border_row_sum :
    (∑ k : Fin 172,
      (PhysicalWitness.minorCols.getD k.val #[]).getD 172 0 *
        PhysicalWitness.borderValues.getD k.val 0) =
      PhysicalWitness.NaturalBorder.sparseRowProduct := by
  let f (k : Fin 172) : Nat :=
    (PhysicalWitness.minorCols.getD k.val #[]).getD 172 0 *
      PhysicalWitness.borderValues.getD k.val 0
  let s : Finset (Fin 172) := {65, 66, 67}
  have hs : (∑ k ∈ s, f k) = ∑ k : Fin 172, f k := by
    apply Finset.sum_subset (Finset.subset_univ s)
    intro k _ hnot
    rcases PhysicalWitness.NaturalBorder.row_support k with hsupport | hzero
    · have hmem : k ∈ s := by
        simp only [s, Finset.mem_insert, Finset.mem_singleton]
        rcases hsupport with h | h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Fin.ext h))
      exact (hnot hmem).elim
    · dsimp only [f]
      rw [hzero, Nat.zero_mul]
  change (∑ k : Fin 172, f k) = _
  rw [← hs]
  change (∑ k ∈ ({65, 66, 67} : Finset (Fin 172)), f k) =
    PhysicalWitness.NaturalBorder.sparseRowProduct
  rw [Finset.sum_insert (by decide : (65 : Fin 172) ∉ ({66, 67} : Finset (Fin 172))),
    Finset.sum_insert (by decide : (66 : Fin 172) ∉ ({67} : Finset (Fin 172))),
    Finset.sum_singleton]
  exact (Nat.add_assoc
    (PhysicalWitness.minorCol65.getD 172 0 * PhysicalWitness.borderValues.getD 65 0)
    (PhysicalWitness.minorCol66.getD 172 0 * PhysicalWitness.borderValues.getD 66 0)
    (PhysicalWitness.minorCol67.getD 172 0 * PhysicalWitness.borderValues.getD 67 0)).symm

theorem border_row_pairing_eq_cast :
    (∑ k : Fin 172,
      ((PhysicalWitness.minorCols.getD k.val #[]).getD 172 0 : ZMod 3943) *
        (PhysicalWitness.borderValues.getD k.val 0 : ZMod 3943)) =
      (PhysicalWitness.NaturalBorder.sparseRowProduct : ZMod 3943) := by
  rw [← natural_border_row_sum]
  simp only [Nat.cast_sum, Nat.cast_mul]

theorem border_row_pairing_residue :
    (∑ k : Fin 172,
      ((PhysicalWitness.minorCols.getD k.val #[]).getD 172 0 : ZMod 3943) *
        (PhysicalWitness.borderValues.getD k.val 0 : ZMod 3943)) =
      (1891 : ZMod 3943) := by
  rw [border_row_pairing_eq_cast, ← ZMod.natCast_mod,
    PhysicalWitness.NaturalBorder.row_product_residue]
  exact Nat.cast_ofNat

theorem border_corner_zero :
    (PhysicalWitness.minorCol172.getD 172 0 : ZMod 3943) = 0 := by
  rw [PhysicalWitness.NaturalBorder.corner_zero, Nat.cast_zero]

theorem border_schur_value :
    (PhysicalWitness.minorCol172.getD 172 0 : ZMod 3943) -
      (∑ k : Fin 172,
        ((PhysicalWitness.minorCols.getD k.val #[]).getD 172 0 : ZMod 3943) *
          (PhysicalWitness.borderValues.getD k.val 0 : ZMod 3943)) =
      (2052 : ZMod 3943) := by
  rw [border_corner_zero, border_row_pairing_residue]
  decide +kernel

theorem packed_border_schur_value :
    (PhysicalWitness.minorCol172.getD 172 0 : ZMod 3943) -
      (((Matrix.of fun (_ : Fin 1) (k : Fin 172) =>
          ((PhysicalWitness.minorCols.getD k.val #[]).getD 172 0 : ZMod 3943)) *
        leftInverseWitness *
        (Matrix.of fun (k : Fin 172) (_ : Fin 1) =>
          (PhysicalWitness.minorCol172.getD k.val 0 : ZMod 3943))) 0 0) = (2052 : ZMod 3943) := by
  rw [Matrix.mul_assoc, packed_border_solution]
  exact border_schur_value

theorem packed_border_schur_ne_zero :
    (PhysicalWitness.minorCol172.getD 172 0 : ZMod 3943) -
      (((Matrix.of fun (_ : Fin 1) (k : Fin 172) =>
          ((PhysicalWitness.minorCols.getD k.val #[]).getD 172 0 : ZMod 3943)) *
        leftInverseWitness *
        (Matrix.of fun (k : Fin 172) (_ : Fin 1) =>
          (PhysicalWitness.minorCol172.getD k.val 0 : ZMod 3943))) 0 0) ≠ 0 := by
  rw [packed_border_schur_value]
  decide +kernel

end Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate
