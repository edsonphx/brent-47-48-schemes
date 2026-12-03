import Brent.Paper2.Nonlinear.CrossRuling
import Mathlib.Tactic.NormNum
import Brent.Paper2.Nonlinear.CrossFirstLowerOriginalMinorCertificate
import Brent.Paper2.Residual.GaussianInverseCorrectness

namespace Brent.Paper2.Nonlinear.CrossRuling
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
/-! Independent original determinant residue: 438. -/
def inverse01 : M 160 := inv (cache (minor 0 1))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem inverse_entries01 : ∀ i j : Fin 160,
    (inverse01*minor 0 1) i j=(1 : M 160) i j := by
  have hraw : inverse01 = Residual.InverseReplay.inverse (minor 0 1) :=
    congrArg (fun a : M 160 => Residual.InverseReplay.inverse a)
      (CrossProjectorEvaluation.cache_eq (minor 0 1))
  have hproduct := Residual.GaussianEliminationStages.inverse_mul_of_left_inverse
    (minor 0 1) CrossFirstLowerPackedWitness.leftInverseWitness
    CrossFirstLowerPackedWitness.witness_original_product
  have hmatrix : inverse01 * minor 0 1 = (1 : M 160) :=
    (congrArg (fun a : M 160 => a * minor 0 1) hraw).trans hproduct
  intro i j
  exact congrFun (congrFun hmatrix i) j

theorem minor_nonzero01 : (minor 0 1).det≠0 := by
  intro h
  have hd := congrArg Matrix.det (Matrix.ext inverse_entries01)
  rw [Matrix.det_mul,h,mul_zero,Matrix.det_one] at hd
  exact zero_ne_one hd
end Brent.Paper2.Nonlinear.CrossRuling
