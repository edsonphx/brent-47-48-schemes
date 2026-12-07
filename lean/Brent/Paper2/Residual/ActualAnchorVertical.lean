import Brent.Paper2.Residual.ActualAnchorPhysical
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Three vertical derivative rows of the actual source at u=1.
The characteristic-zero source still needs an exact binding; the
following entries are the modular derivative certificate, not a
standalone proof of generic compatibility or source dominance. -/
namespace Brent.Paper2.Residual.ActualAnchor
local instance : Fact (Nat.Prime 3943) := ⟨by norm_num⟩

def verticalRows : Fin 3 → Fin 512 := ![0,256,257]
def verticalMinorF : Matrix (Fin 3) (Fin 3) F :=
  !![600,0,0;1709,2528,1566;3784,760,2346]
theorem vertical_minor_mod : verticalMinorF.det=2206 := by decide
theorem cubic_b_partial_mod : (2300 : F)≠0 := by decide

def baseModuliMinorQ : Rat := 10152765/32444416
theorem base_moduli_minor : baseModuliMinorQ≠0 := by decide
theorem base_moduli_residue :
    ((baseModuliMinorQ.num : F)/(baseModuliMinorQ.den : F))=1664 := by decide +kernel

theorem joint_minor_mod : (1664 : F)*verticalMinorF.det=3794 := by
  rw [vertical_minor_mod]
  decide

end Brent.Paper2.Residual.ActualAnchor
