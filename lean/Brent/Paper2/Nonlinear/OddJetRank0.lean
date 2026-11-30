import Brent.Paper2.Nonlinear.OddJetOperator
import Brent.Paper2.Closure

namespace Brent.Paper2.Nonlinear.OddJet
open CrossRuling (F M cache inv)
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩

/-! Original signed determinant residue: 456. -/
def inverse0 : M 448 := inv (cache (minor 0))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem inverse_entries0 : ∀ i j : Fin 448,
    (inverse0*minor 0) i j=(1 : M 448) i j := by decide

theorem minor_nonzero0 : (minor 0).det≠0 := by
  intro h
  have hd := congrArg Matrix.det (Matrix.ext inverse_entries0)
  rw [Matrix.det_mul,h,mul_zero,Matrix.det_one] at hd
  exact zero_ne_one hd

end Brent.Paper2.Nonlinear.OddJet
