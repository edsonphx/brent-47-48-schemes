import Brent.Paper2.Residual.ActualAnchorPackedMinorCertificate
import Brent.Paper2.Residual.ActualAnchorPhysicalWitnessPackedCast

/-! The original literal witness product follows from the checked packed product
and the exact natural-number identities for both original tables. No physical
Jacobian entry binding or bordered determinant is assumed or proved here. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalWitness

open Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate

/-- The leading original witness table is the checked packed minor matrix. -/
theorem minor_matrix_eq_packed :
    Matrix.of (fun i j : Fin 172 =>
      (((minorCols.getD j.val #[]).getD i.val 0 : Nat) : ZMod 3943)) =
      minorTable := by
  exact Matrix.ext (fun i j => minor_entries_cast_eq_packed i j)

/-- The original literal inverse is the checked packed inverse matrix. -/
theorem left_inverse_matrix_eq_packed :
    Matrix.of (fun i j : Fin 172 =>
      (((leftRows.getD i.val #[]).getD j.val 0 : Nat) : ZMod 3943)) =
      leftInverseWitness := by
  exact Matrix.ext (fun i j => left_inverse_entries_cast_eq_packed i j)

/-- Exact left-inverse identity for the two unchanged literal witness tables. -/
theorem literal_left_inverse_product :
    Matrix.of (fun i k : Fin 172 =>
      (((leftRows.getD i.val #[]).getD k.val 0 : Nat) : ZMod 3943)) *
    Matrix.of (fun k j : Fin 172 =>
      (((minorCols.getD j.val #[]).getD k.val 0 : Nat) : ZMod 3943)) =
      (1 : Matrix (Fin 172) (Fin 172) (ZMod 3943)) := by
  rw [left_inverse_matrix_eq_packed, minor_matrix_eq_packed]
  exact witness_product

end Brent.Paper2.Residual.ActualAnchor.PhysicalWitness
