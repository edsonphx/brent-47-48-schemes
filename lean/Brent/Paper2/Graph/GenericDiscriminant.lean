import Brent.Paper2.ActualGraph
import Brent.Paper2.Graph.RationalSquare

namespace Brent.Paper2.Graph

open Polynomial
variable {K : Type*} [Field K]

/-- D(z)=z Q(z), retaining the actual graph discriminant of the
receiving-family construction. -/
noncomputable def remainingFactor (A T c : K) : Polynomial K :=
  (X+C 2) *
    (X*(X+C 2)*C ((1-c)^2) +
      C (4*A*c/ActualGraph.κbase A T) *
        (C (T+1)*X+C (2*T))*(C (T+1)*X+C 2))

noncomputable def discriminantPolynomial (A T c : K) : Polynomial K :=
  X*remainingFactor A T c

theorem discriminant_eval (A T c z : K) :
    (discriminantPolynomial A T c).eval z = ActualGraph.delta A T z c := by
  simp [discriminantPolynomial,remainingFactor,ActualGraph.delta,
    ActualGraph.pencil,div_eq_mul_inv] <;> ring

theorem remainingFactor_at_zero (A T c : K) :
    (remainingFactor A T c).eval 0 = 32*A*c*T/ActualGraph.κbase A T := by
  simp [remainingFactor,div_eq_mul_inv] <;> ring

theorem remainingFactor_nonzero (A T c : K) (h32 : (32 : K)≠0)
    (hA : A≠0) (hT : T≠0) (hc : c≠0)
    (hκ : ActualGraph.κbase A T≠0) :
    (remainingFactor A T c).eval 0 ≠ 0 := by
  rw [remainingFactor_at_zero]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h32 hA) hc) hT) hκ

/-- The discriminant is not a square even when K is an algebraic
closure of the coefficient field, provided the displayed coefficients
remain nonzero. The statement is uniform in K. -/
theorem actual_discriminant_not_square (A T c : K)
    (h32 : (32 : K)≠0) (hA : A≠0) (hT : T≠0) (hc : c≠0)
    (hκ : ActualGraph.κbase A T≠0) (x : RatFunc K) :
    x^2 ≠ algebraMap (Polynomial K) (RatFunc K)
      (discriminantPolynomial A T c) :=
  not_square_ratFunc (remainingFactor A T c)
    (remainingFactor_nonzero A T c h32 hA hT hc hκ) x

end Brent.Paper2.Graph
