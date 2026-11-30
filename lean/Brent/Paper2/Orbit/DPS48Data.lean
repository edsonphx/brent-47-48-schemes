import Brent.Paper2.Orbit.Families
import Brent.Paper2.RationalUpper

/-! Explicit selection of 141 independent symmetry generators at
the original DPS48 point. The three omitted generators are 47,
142 and 143, in the vertex/scaling numbering of Orbit.Base. -/
namespace Brent.Paper2.Orbit.DPS48
open Brent.PackedRank

def directions (i : Fin 141) : Generator 48 :=
  if i.val<47 then ⟨i.val,by omega⟩ else ⟨i.val+1,by omega⟩

theorem directions_inj : Function.Injective directions := by
  intro i j h
  apply Fin.ext
  have hv := congrArg Fin.val h
  unfold directions at hv
  split_ifs at hv <;> omega

def rowInt (i : Fin 141) (x : V48) : Int :=
  coefficient dps48Int (directions i) x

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
