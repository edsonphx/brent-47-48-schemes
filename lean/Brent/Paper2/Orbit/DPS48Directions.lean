import Brent.Paper2.Orbit.Coefficients
import Brent.Paper2.DPS48Coordinates
import Brent.Paper2.Data

/-! The original selection of 141 symmetry generators for the ordered DPS48
point, independent of the finite rank replay. -/
namespace Brent.Paper2.Orbit.DPS48

def directions (i : Fin 141) : Generator 48 :=
  if i.val<47 then ⟨i.val,by omega⟩ else ⟨i.val+1,by omega⟩

theorem directions_inj : Function.Injective directions := by
  intro i j h
  apply Fin.ext
  have hv := congrArg Fin.val h
  unfold directions at hv
  split_ifs at hv <;> dsimp only at hv <;> omega

def rowInt (i : Fin 141) (x : V48) : Int :=
  coefficient dps48Int (directions i) x

end Brent.Paper2.Orbit.DPS48
