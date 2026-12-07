import Brent.Paper2.Nonlinear.SourceTangentAtZero
import Brent.Paper2.Nonlinear.PfaffianCongruenceWords

/-! Polynomial adjugate formulas for the original physical tangent
reference. No source nonvanishing assumptions enter these identities. -/
namespace Brent.Paper2.Nonlinear.Receiving.SourceTangentAtZero
open PhysicalSource SkewProduct
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def omegaEntries (b : Base K) : Fin 6 → K :=
  ![0, b.s*b.T*(b.r+1), -b.r*(b.s-1),
    (b.A+1)*b.r*b.T*(b.s-1), (b.A+1)*b.r*(b.r+1), 0]

theorem omega_skew (b : Base K) : omega b = skew (omegaEntries b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [omega, omegaEntries, skew] <;> ring

theorem middle_adjugate (b : Base K) :
    middle b = SkewProduct.pf (omegaEntries b) • (receiver b 0).adjugate := by
  unfold middle gram0 row
  rw [omega_skew]
  change PfaffianCongruenceWords.padj
    ((receiver b 0).transpose * skew (omegaEntries b) * receiver b 0) *
    ((receiver b 0).transpose * skew (omegaEntries b)) = _
  rw [← mul_assoc]
  exact PfaffianCongruenceWords.pull_right _ _

theorem adjugate0_pull (b : Base K) :
    adjugate0 b = PfaffianAdjugate.adj (omegaEntries b) *
      (receiver b 0).adjugate.transpose := by
  unfold adjugate0 gram0 row
  rw [omega_skew]
  exact PfaffianCongruenceWords.pull_left _ _

theorem adjugate3_pull (b : Base K) :
    adjugate3 b = PfaffianAdjugate.adj (omegaEntries b) *
      (receiver b 1).adjugate.transpose := by
  unfold adjugate3 gram2 row
  rw [omega_skew]
  exact PfaffianCongruenceWords.pull_left _ _

theorem pf_gram0 (b : Base K) :
    pf (gram0 b) = (receiver b 0).det * SkewProduct.pf (omegaEntries b) := by
  unfold gram0 row
  rw [omega_skew]
  exact PfaffianCongruenceWords.pf_congruence _ _

end Brent.Paper2.Nonlinear.Receiving.SourceTangentAtZero
