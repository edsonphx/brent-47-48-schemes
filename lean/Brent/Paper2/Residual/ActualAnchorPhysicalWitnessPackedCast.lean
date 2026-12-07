import Brent.Paper2.Residual.ActualAnchorPhysicalWitnessPacked
import Brent.Paper2.Residual.ActualAnchorPackedMinorData

/-! Cast the complete natural witness-table equalities into the original
finite field. Both packed tables and every original witness entry are unchanged. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalWitness

open Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate

theorem minor_entries_cast_eq_packed (i j : Fin 172) :
    (((minorCols.getD j.val #[]).getD i.val 0 : Nat) : ZMod 3943) =
      minorTable i j := by
  change (((minorCols.getD j.val #[]).getD i.val 0 : Nat) : ZMod 3943) =
    (naturalEntry minorRows i.val j.val : ZMod 3943)
  rw [minor_entries_eq_packed i j]
  rfl

theorem left_inverse_entries_cast_eq_packed (i j : Fin 172) :
    (((leftRows.getD i.val #[]).getD j.val 0 : Nat) : ZMod 3943) =
      leftInverseWitness i j := by
  change (((leftRows.getD i.val #[]).getD j.val 0 : Nat) : ZMod 3943) =
    (naturalEntry inverseRows i.val j.val : ZMod 3943)
  rw [left_inverse_entries_eq_packed i j]
  rfl

end Brent.Paper2.Residual.ActualAnchor.PhysicalWitness
