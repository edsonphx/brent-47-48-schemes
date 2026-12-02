import Brent.Paper2.Residual.ActualAnchorNaturalWitnessBorderSum
import Brent.Paper2.Residual.ActualAnchorPhysicalWitnessPacked
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic

/-! Exact transport of the checked natural border certificates into the original
finite field. The original literal inverse, column, row and solution are retained.
The physical Jacobian and its leading determinant are not dependencies. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalWitness
open Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate
open scoped BigOperators

private theorem last_column_eq : minorCols.getD 172 #[] = minorCol172 := rfl

private theorem column_product_eq_sum (i : Fin 172) :
    NaturalBorder.columnProduct i =
      ∑ k : Fin 172, NaturalProduct.naturalEntry NaturalProduct.inverseRows i.val k.val *
        minorCol172.getD k.val 0 := by
  unfold NaturalBorder.columnProduct
  have hrange : (List.range 172).Nodup := List.nodup_range
  rw [← List.sum_toFinset _ hrange]
  rw [List.toFinset_range, Finset.sum_range]
  rfl

/-- The original supplied inverse sends the original final column to the
original supplied border solution. Only eight column entries are nonzero. -/
theorem literal_inverse_border :
    Matrix.of (fun i k : Fin 172 =>
      (((leftRows.getD i.val #[]).getD k.val 0 : Nat) : ZMod 3943)) *
    Matrix.of (fun k : Fin 172 => fun _ : Fin 1 =>
      (((minorCols.getD 172 #[]).getD k.val 0 : Nat) : ZMod 3943)) =
    Matrix.of (fun i : Fin 172 => fun _ : Fin 1 =>
      ((borderValues.getD i.val 0 : Nat) : ZMod 3943)) := by
  apply Matrix.ext
  intro i c
  change (∑ k : Fin 172,
    (((leftRows.getD i.val #[]).getD k.val 0 : Nat) : ZMod 3943) *
      (((minorCols.getD 172 #[]).getD k.val 0 : Nat) : ZMod 3943)) = _
  rw [last_column_eq]
  simp only [left_inverse_entries_eq_packed]
  calc
    _ = (NaturalBorder.columnProduct i : ZMod 3943) := by
      rw [column_product_eq_sum]
      simp only [Nat.cast_sum, Nat.cast_mul]
    _ = _ := by
      rw [← ZMod.natCast_mod, NaturalBorder.column_product_residue]

private theorem row_product_eq_sparse :
    (∑ j : Fin 172, (minorCols.getD j.val #[]).getD 172 0 *
      borderValues.getD j.val 0) = NaturalBorder.sparseRowProduct := by
  let f : Fin 172 → Nat := fun j =>
    (minorCols.getD j.val #[]).getD 172 0 * borderValues.getD j.val 0
  have hs : (∑ j : Fin 172, f j) =
      ∑ j ∈ ({65, 66, 67} : Finset (Fin 172)), f j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    rcases NaturalBorder.row_support j with h | hz
    · have hm : j ∈ ({65, 66, 67} : Finset (Fin 172)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases h with h | h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Fin.ext h))
      exact False.elim (hj hm)
    · change (minorCols.getD j.val #[]).getD 172 0 * borderValues.getD j.val 0 = 0
      rw [hz, Nat.zero_mul]
  change (∑ j : Fin 172, f j) = _
  rw [hs]
  have h65 : (65 : Fin 172) ∉ ({66, 67} : Finset (Fin 172)) := by decide
  have h66 : (66 : Fin 172) ∉ ({67} : Finset (Fin 172)) := by decide
  rw [Finset.sum_insert h65, Finset.sum_insert h66, Finset.sum_singleton]
  change
    minorCol65.getD 172 0 * borderValues.getD 65 0 +
      (minorCol66.getD 172 0 * borderValues.getD 66 0 +
        minorCol67.getD 172 0 * borderValues.getD 67 0) =
    (minorCol65.getD 172 0 * borderValues.getD 65 0 +
      minorCol66.getD 172 0 * borderValues.getD 66 0) +
        minorCol67.getD 172 0 * borderValues.getD 67 0
  exact (Nat.add_assoc _ _ _).symm

/-- The last-row product uses the three checked original support positions. -/
theorem literal_last_row_product :
    (Matrix.of (fun _ : Fin 1 => fun j : Fin 172 =>
      (((minorCols.getD j.val #[]).getD 172 0 : Nat) : ZMod 3943)) *
    Matrix.of (fun j : Fin 172 => fun _ : Fin 1 =>
      ((borderValues.getD j.val 0 : Nat) : ZMod 3943))) 0 0 = 1891 := by
  change (∑ j : Fin 172,
    (((minorCols.getD j.val #[]).getD 172 0 : Nat) : ZMod 3943) *
      ((borderValues.getD j.val 0 : Nat) : ZMod 3943)) = _
  calc
    _ = ((∑ j : Fin 172, (minorCols.getD j.val #[]).getD 172 0 *
        borderValues.getD j.val 0 : Nat) : ZMod 3943) := by
      simp only [Nat.cast_sum, Nat.cast_mul]
    _ = (NaturalBorder.sparseRowProduct : ZMod 3943) :=
      congrArg (fun a : Nat => (a : ZMod 3943)) row_product_eq_sparse
    _ = _ := by
      rw [← ZMod.natCast_mod, NaturalBorder.row_product_residue]

/-- The original bordered witness has Schur scalar 2052 in its original field. -/
theorem literal_schur_scalar :
    (((minorCols.getD 172 #[]).getD 172 0 : Nat) : ZMod 3943) -
      (Matrix.of (fun _ : Fin 1 => fun j : Fin 172 =>
        (((minorCols.getD j.val #[]).getD 172 0 : Nat) : ZMod 3943)) *
      Matrix.of (fun j : Fin 172 => fun _ : Fin 1 =>
        ((borderValues.getD j.val 0 : Nat) : ZMod 3943))) 0 0 = 2052 := by
  rw [last_column_eq, NaturalBorder.corner_zero, literal_last_row_product]
  decide +kernel

end Brent.Paper2.Residual.ActualAnchor.PhysicalWitness
