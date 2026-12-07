import Brent.Paper2.Geometry.ActualReceiverMinor

/-! The original receiver five-minor in the four retained cyclic
coordinate directions. Only the finite-field determinant jets are
evaluated; rational transport is proved separately. -/
namespace Brent.Paper2.Geometry.ActualReceiverMinor
open Residual.ActualAnchor
local instance : Fact (Nat.Prime 3943) := ⟨by norm_num⟩

def cyclicJet (p : Fin 88) : Matrix I (Fin 64) (DualNumber F) :=
  fun k l => ⟨T 0 k (Fin.ofNat 8 (l.val/8)) (Fin.ofNat 8 l.val),
    Residual.ActualAnchor.direction 0 p k
      (Fin.ofNat 8 (l.val/8)) (Fin.ofNat 8 l.val)⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cyclic_jet_value (l : Fin 4) :
    (minor (cyclicJet ⟨64+l.val,by have := l.isLt; omega⟩)).snd=
      (![0,2427,627,2753] : Fin 4 → F) l := by
  fin_cases l <;> decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- The computed original determinant jet is the prescribed scaled
row of the unchanged augmented physical witness. -/
theorem cyclic_jet_binding (l : Fin 4) :
    (minor (cyclicJet ⟨64+l.val,by have := l.isLt; omega⟩)).snd=
      schurPivot.det*augmentedMinor (Fin.last 172)
        ⟨64+l.val,by have := l.isLt; omega⟩ := by
  rw [cyclic_jet_value,schur_minor,augmented_eq_lit]
  fin_cases l <;> decide +kernel

end Brent.Paper2.Geometry.ActualReceiverMinor
