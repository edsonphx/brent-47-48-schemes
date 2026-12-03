import Brent.Paper2.Residual.ActualAnchorNaturalWitnessBorderSum
import Brent.Paper2.Residual.ActualAnchorPackedMinorData
import Mathlib.Algebra.BigOperators.Fin

/-! Cast the full original natural column product into the packed finite-field
matrix. The inverse table and every original border entry are unchanged. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate

open scoped BigOperators

theorem natural_border_column_sum (i : Fin 172) :
    PhysicalWitness.NaturalBorder.columnProduct i =
      ∑ k : Fin 172, naturalEntry inverseRows i.val k.val *
        PhysicalWitness.minorCol172.getD k.val 0 := by
  unfold PhysicalWitness.NaturalBorder.columnProduct
  have hrows : NaturalProduct.inverseRows = inverseRows := rfl
  rw [hrows]
  change ((List.range 172).map fun k =>
    naturalEntry inverseRows i.val k *
      PhysicalWitness.minorCol172.getD k 0).sum = _
  have hrange : (List.range 172).Nodup := List.nodup_range
  rw [← List.sum_toFinset _ hrange]
  rw [List.toFinset_range, Finset.sum_range]

theorem border_column_product_eq_cast (i : Fin 172) :
    (∑ k : Fin 172, leftInverseWitness i k *
      (PhysicalWitness.minorCol172.getD k.val 0 : ZMod 3943)) =
      (PhysicalWitness.NaturalBorder.columnProduct i : ZMod 3943) := by
  rw [natural_border_column_sum]
  simp only [leftInverseWitness, matrixOfRows, Nat.cast_sum, Nat.cast_mul]

theorem border_column_solution (i : Fin 172) :
    (∑ k : Fin 172, leftInverseWitness i k *
      (PhysicalWitness.minorCol172.getD k.val 0 : ZMod 3943)) =
      (PhysicalWitness.borderValues.getD i.val 0 : ZMod 3943) := by
  rw [border_column_product_eq_cast, ← ZMod.natCast_mod,
    PhysicalWitness.NaturalBorder.column_product_residue]

theorem packed_border_solution :
    leftInverseWitness *
      (Matrix.of fun (i : Fin 172) (_ : Fin 1) =>
        (PhysicalWitness.minorCol172.getD i.val 0 : ZMod 3943)) =
      (Matrix.of fun (i : Fin 172) (_ : Fin 1) =>
        (PhysicalWitness.borderValues.getD i.val 0 : ZMod 3943)) := by
  apply Matrix.ext
  intro i j
  exact border_column_solution i

end Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate
