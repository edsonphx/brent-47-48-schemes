import Brent.Paper2.Nonlinear.OddRulingOperator
import Brent.Census.Minors
import Mathlib.Tactic.NormNum

/-! The arithmetic replay of the selected 448-square minor gives
462 modulo 1013. The Lean checker instead checks its entire left
inverse, so the determinant receipt is not assumed. This proves
injectivity of this specialized coefficient operator only. -/
namespace Brent.Paper2.Nonlinear.OddRuling
local instance : Fact (Nat.Prime 1013) := ⟨by norm_num⟩

def leftInverse : M 448 := inv (cache minor)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem inverse_entries : ∀ i j : Fin 448,
    (leftInverse*minor) i j=(1 : M 448) i j := by decide +kernel

theorem minor_nonzero : minor.det≠0 := by
  intro h
  have hd := congrArg Matrix.det (Matrix.ext inverse_entries)
  rw [Matrix.det_mul,h,mul_zero,Matrix.det_one] at hd
  exact zero_ne_one hd

theorem kernel_zero (v : Fin 448 → F) (h : operator.mulVec v=0) : v=0 := by
  have hm : minor.mulVec v=0 := by
    funext i
    change operator.mulVec v (selected i)=0
    exact congrFun h (selected i)
  have hu : IsUnit minor := (Matrix.isUnit_iff_isUnit_det minor).mpr
    (isUnit_iff_ne_zero.mpr minor_nonzero)
  exact (Matrix.mulVec_injective_iff_isUnit.mpr hu)
    (hm.trans (Matrix.mulVec_zero minor).symm)

end Brent.Paper2.Nonlinear.OddRuling
