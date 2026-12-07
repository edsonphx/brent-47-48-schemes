import Brent.Paper2.Nonlinear.SourceTangentRemainder
import Brent.Paper2.Nonlinear.SourceTangentAdjugateWords
import Brent.Paper2.Nonlinear.PfaffianPencilCoefficients

/-! Pull mixed Gram coefficients through the original receiving
pencil before expanding the physical source arithmetic. -/
namespace Brent.Paper2.Nonlinear.Receiving.SourceTangentRemainder

open PhysicalSource SourceTangentAtZero
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]
set_option Elab.async false
set_option maxHeartbeats 10000

theorem middleCoefficient_zero_pull (b : Base K) :
    middleCoefficient b 0=SkewProduct.pf (omegaEntries b) •
      (receiver b 0).adjugate := by
  change middle b=SkewProduct.pf (omegaEntries b) • (receiver b 0).adjugate
  exact middle_adjugate b

theorem middleCoefficient_one_pull (b : Base K) :
    middleCoefficient b 1=SkewProduct.pf (omegaEntries b) •
      PfaffianPencilCoefficients.cofactorLinear (receiver b 0) (receiver b 1) := by
  change SourceTangentAtZero.adj (gram0 b)*row b 1+
    SourceTangentAtZero.adj (gram1 b)*row b 0=_
  unfold gram0 gram1 row
  rw [omega_skew]
  exact PfaffianPencilCoefficients.middle_linear_pull
    (receiver b 0) (receiver b 1) (omegaEntries b)

theorem middleCoefficient_two_pull (b : Base K) :
    middleCoefficient b 2=SkewProduct.pf (omegaEntries b) •
      PfaffianPencilCoefficients.cofactorQuadratic (receiver b 0) (receiver b 1) := by
  change SourceTangentAtZero.adj (gram1 b)*row b 1+
    SourceTangentAtZero.adj (gram2 b)*row b 0=_
  unfold gram1 gram2 row
  rw [omega_skew]
  exact PfaffianPencilCoefficients.middle_quadratic_pull
    (receiver b 0) (receiver b 1) (omegaEntries b)

theorem middleCoefficient_three_pull (b : Base K) :
    middleCoefficient b 3=SkewProduct.pf (omegaEntries b) •
      (receiver b 1).adjugate := by
  change SourceTangentAtZero.adj (gram2 b)*row b 1=_
  unfold gram2 row
  rw [omega_skew,← mul_assoc]
  exact PfaffianCongruenceWords.pull_right (receiver b 1) (omegaEntries b)

theorem adjugate1_pull (b : Base K) :
    adjugate1 b=PfaffianAdjugate.adj (omegaEntries b)*
      (PfaffianPencilCoefficients.cofactorLinear
        (receiver b 0) (receiver b 1)).transpose := by
  unfold adjugate1 gram0 gram1 row
  rw [omega_skew,add_comm]
  exact PfaffianPencilCoefficients.left_linear_pull
    (receiver b 0) (receiver b 1) (omegaEntries b)

theorem adjugate2_pull (b : Base K) :
    adjugate2 b=PfaffianAdjugate.adj (omegaEntries b)*
      (PfaffianPencilCoefficients.cofactorQuadratic
        (receiver b 0) (receiver b 1)).transpose := by
  unfold adjugate2 gram1 gram2 row
  rw [omega_skew,add_comm]
  exact PfaffianPencilCoefficients.left_quadratic_pull
    (receiver b 0) (receiver b 1) (omegaEntries b)

end Brent.Paper2.Nonlinear.Receiving.SourceTangentRemainder
