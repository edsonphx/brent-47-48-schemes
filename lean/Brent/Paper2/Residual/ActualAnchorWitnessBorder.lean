import Brent.Paper2.Residual.ActualAnchorNaturalWitnessSchur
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

set_option maxRecDepth 1000000 in
private theorem last_column_eq : minorCols.getD 172 #[] = minorCol172 := rfl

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
  exact border_column_solution i

/-- The last-row product uses the three checked original support positions. -/
theorem literal_last_row_product :
    (Matrix.of (fun _ : Fin 1 => fun j : Fin 172 =>
      (((minorCols.getD j.val #[]).getD 172 0 : Nat) : ZMod 3943)) *
    Matrix.of (fun j : Fin 172 => fun _ : Fin 1 =>
      ((borderValues.getD j.val 0 : Nat) : ZMod 3943))) 0 0 = 1891 := by
  change (∑ j : Fin 172,
    (((minorCols.getD j.val #[]).getD 172 0 : Nat) : ZMod 3943) *
      ((borderValues.getD j.val 0 : Nat) : ZMod 3943)) = _
  exact border_row_pairing_residue

/-- The original bordered witness has Schur scalar 2052 in its original field. -/
theorem literal_schur_scalar :
    (((minorCols.getD 172 #[]).getD 172 0 : Nat) : ZMod 3943) -
      (Matrix.of (fun _ : Fin 1 => fun j : Fin 172 =>
        (((minorCols.getD j.val #[]).getD 172 0 : Nat) : ZMod 3943)) *
      Matrix.of (fun j : Fin 172 => fun _ : Fin 1 =>
        ((borderValues.getD j.val 0 : Nat) : ZMod 3943))) 0 0 = 2052 := by
  rw [last_column_eq]
  exact border_schur_value

end Brent.Paper2.Residual.ActualAnchor.PhysicalWitness
