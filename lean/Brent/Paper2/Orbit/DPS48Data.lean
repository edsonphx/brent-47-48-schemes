import Brent.Paper2.Orbit.DPS48Directions
import Brent.Paper2.Orbit.Families
import Brent.Paper2.RationalUpper

/-! Explicit selection of 141 independent symmetry generators at
the original DPS48 point. The three omitted generators are 47,
142 and 143, in the vertex/scaling numbering of Orbit.Base. -/
namespace Brent.Paper2.Orbit.DPS48
open Brent.PackedRank

def original (i : Fin 141) : SparseRow.Row :=
  SparseRow.ofIndexed fun j : Fin 2304 =>
    (j.val,rowInt i ((variableNumber 48).symm j))

theorem original_entry (i : Fin 141) (x : V48) :
    SparseRow.coefficient (variableNumber 48 x).val (original i)=rowInt i x := by
  rw [original,SparseRow.coefficient_ofIndexed]
  simp only [Fin.val_inj]
  simp

def trace : Trace 141 2304 141 := build 3 original

end Brent.Paper2.Orbit.DPS48
