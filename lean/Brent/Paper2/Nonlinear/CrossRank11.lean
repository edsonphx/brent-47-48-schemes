import Brent.Paper2.Nonlinear.CrossRuling
import Mathlib.Tactic.NormNum
import Brent.Paper2.Nonlinear.CrossSecondLowerOriginalMinorCertificate
import Brent.Paper2.Residual.GaussianInverseCorrectness

namespace Brent.Paper2.Nonlinear.CrossRuling
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
/-! Independent original determinant residue: 945. -/
def inverse11 : M 160 := inv (cache (minor 1 1))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem inverse_entries11 : ∀ i j : Fin 160,
    (inverse11*minor 1 1) i j=(1 : M 160) i j := by
  have hraw : inverse11 = Residual.InverseReplay.inverse (minor 1 1) :=
    congrArg (fun a : M 160 => Residual.InverseReplay.inverse a)
      (CrossProjectorEvaluation.cache_eq (minor 1 1))
  have hproduct := Residual.GaussianEliminationStages.inverse_mul_of_left_inverse
    (minor 1 1) CrossSecondLowerPackedWitness.leftInverseWitness
    CrossSecondLowerPackedWitness.witness_original_product
  have hmatrix : inverse11 * minor 1 1 = (1 : M 160) :=
    (congrArg (fun a : M 160 => a * minor 1 1) hraw).trans hproduct
  intro i j
  exact congrFun (congrFun hmatrix i) j

theorem minor_nonzero11 : (minor 1 1).det≠0 := by
  intro h
  have hd := congrArg Matrix.det (Matrix.ext inverse_entries11)
  rw [Matrix.det_mul,h,mul_zero,Matrix.det_one] at hd
  exact zero_ne_one hd
end Brent.Paper2.Nonlinear.CrossRuling
