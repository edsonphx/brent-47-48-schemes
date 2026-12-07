import Brent.Paper2.Orbit.DPS48Directions
import Brent.Paper2.Jacobian

/-! Original sparse orbit rows, without rank or trace dependencies. -/
namespace Brent.Paper2.Orbit.DPS48

def original (i : Fin 141) : SparseRow.Row :=
  SparseRow.ofIndexed fun j : Fin 2304 =>
    (j.val,rowInt i ((variableNumber 48).symm j))

theorem original_entry (i : Fin 141) (x : V48) :
    SparseRow.coefficient (variableNumber 48 x).val (original i)=rowInt i x := by
  rw [original,SparseRow.coefficient_ofIndexed]
  simp only [Fin.val_inj]
  simp

end Brent.Paper2.Orbit.DPS48
