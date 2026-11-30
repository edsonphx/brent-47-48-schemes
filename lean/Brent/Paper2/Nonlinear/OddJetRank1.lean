import Brent.Paper2.Nonlinear.OddJetOperator
import Brent.Paper2.Closure

namespace Brent.Paper2.Nonlinear.OddJet
open CrossRuling (F M cache inv)
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩

/-! Original signed determinant residue: 742. -/
def inverse1 : M 448 := inv (cache (minor 1))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem inverse_entries1 : ∀ i j : Fin 448,
    (inverse1*minor 1) i j=(1 : M 448) i j := by decide

theorem minor_nonzero1 : (minor 1).det≠0 := by
  intro h
  have hd := congrArg Matrix.det (Matrix.ext inverse_entries1)
  rw [Matrix.det_mul,h,mul_zero,Matrix.det_one] at hd
  exact zero_ne_one hd

end Brent.Paper2.Nonlinear.OddJet
