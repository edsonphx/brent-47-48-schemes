import Brent.Paper2.Nonlinear.BoundaryCorrectionPolynomials
import Brent.Paper2.Nonlinear.EtaPolynomialFactorization
import Mathlib.Tactic.LinearCombination

/-! Exact reciprocity of the complementary source factors at zero
and infinity. All expressions are the original physical graph
numerators. The main certificates are polynomial identities, so no
root, nonvanishing assumption or numerical specialization is used. -/
namespace Brent.Paper2.Nonlinear.Receiving.SourceBoundaryReciprocity
open PhysicalSource GraphReflection DonorDivisionBoundary EtaPolynomialFactorization
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def zeroSlope (b : Base K) : K :=
  -b.z*hn b+8*b.A*b.T*b.w*(b.z+1)

def infinitySlope (b : Base K) : K :=
  zeroSlope b+8*b.A*b.T*b.z*(b.z+1)

def zeroNumerator (b : Base K) : K :=
  BN b 0 0*zeroSlope b+dn b*b.z-
    4*b.A^2*b.T*b.w^2*(b.z+2)*j12 b*j13 b

/-- The trace in the projective certificate is exactly the original
physical graph slope, including its denominator sign. -/
theorem cg_trace (b : Base K) :
    cg b=(BN b 0 0-BN b 1 1)/xN b := by
  have hx : xN b= -(b.w*(b.A-b.T)*(b.T+1)*(b.w+b.z)*(b.z+2)) := by
    simp [xN, BN]
    ring
  have ht : BN b 0 0-BN b 1 1=
      -((b.A-b.T)^2*(b.w+b.z)^2*(b.z+2)-
        b.A*(b.T+1)^2*b.w^2*(b.z+2)-4*b.A*b.T*b.z) := by
    simp [BN, PhysicalSource.L]
    ring
  rw [hx, ht, neg_div_neg_eq]
  rfl

/-- The apparent quadratic determinant contraction is a single
linear source factor. This equality holds before any division. -/
theorem trace_complement (b : Base K) :
    (BN b 0 0-BN b 1 1)*zeroSlope b-zeroNumerator b=
      b.A*(b.T+1)^2*b.w^2*(b.z+2)*infinitySlope b := by
  simp [zeroNumerator, zeroSlope, infinitySlope, hn, dn, BN,
    tr, det, PhysicalSource.L, j12, j13]
  ring

/-- The coefficient factors at zero and infinity satisfy the
physical trace relation with the original lower-left numerator. -/
theorem cleared_trace_complement (b : Base K) :
    (b.A-b.T)*(b.w+b.z)*
      ((BN b 0 0-BN b 1 1)*zeroSlope b-zeroNumerator b)=
      -(b.A*(b.T+1)*b.w*infinitySlope b*xN b) := by
  rw [trace_complement]
  simp [xN, BN]
  ring

/-- Projective coordinates for the two complementary factors.
These are coefficient roots, not a replacement for the selected
formal receiving root. -/
def zeroRootNumerator (b : Base K) : K := -zeroNumerator b
def zeroRootDenominator (b : Base K) : K := b.A*xN b*zeroSlope b
def infinityRootNumerator (b : Base K) : K :=
  -(b.A-b.T)*(b.w+b.z)*zeroSlope b
def infinityRootDenominator (b : Base K) : K :=
  b.A*(b.T+1)*b.w*infinitySlope b

/-- The denominator-cleared relation `p_inf*(A*p_zero+cg)=1`.
Writing the trace numerator explicitly makes this certificate valid
even where a projective denominator vanishes. -/
theorem projective_reciprocity (b : Base K) :
    infinityRootNumerator b*
      (b.A*xN b*zeroRootNumerator b+
        (BN b 0 0-BN b 1 1)*zeroRootDenominator b)=
      xN b*infinityRootDenominator b*zeroRootDenominator b := by
  have h := cleared_trace_complement b
  dsimp only [zeroRootNumerator, zeroRootDenominator,
    infinityRootNumerator, infinityRootDenominator]
  linear_combination -b.A*xN b*zeroSlope b*h

end Brent.Paper2.Nonlinear.Receiving.SourceBoundaryReciprocity
