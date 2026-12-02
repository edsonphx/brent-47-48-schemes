import Brent.Paper2.Nonlinear.CrossRuling
import Brent.Paper2.Closure
import Mathlib.Tactic.NormNum

namespace Brent.Paper2.Nonlinear.CrossRuling
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
/-! Independent original determinant residue: 705. -/
def inverse10 : M 160 := inv (cache (minor 1 0))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem inverse_entries10 : ∀ i j : Fin 160,
    (inverse10*minor 1 0) i j=(1 : M 160) i j := by decide +kernel

theorem minor_nonzero10 : (minor 1 0).det≠0 := by
  intro h
  have hd := congrArg Matrix.det (Matrix.ext inverse_entries10)
  rw [Matrix.det_mul,h,mul_zero,Matrix.det_one] at hd
  exact zero_ne_one hd
end Brent.Paper2.Nonlinear.CrossRuling
