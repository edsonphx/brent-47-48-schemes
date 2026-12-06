import Brent.Paper2.Graph.GenericDiscriminant
import Mathlib.Algebra.Polynomial.SpecificDegree

/-! The generic quadratic polynomial is irreducible over the
rational function field. Since the proof works over arbitrary
coefficient fields, it also works after extending constants to an
algebraic closure. The identification of the actual five-modulus
base with these coefficient parameters, and descent to the marked
coordinate ring, are separate geometric obligations. -/
namespace Brent.Paper2.Graph

open Polynomial
variable {K : Type*} [Field K]

noncomputable def doubleCover (A T c : K) : Polynomial (RatFunc K) :=
  X^2-C (algebraMap (Polynomial K) (RatFunc K)
    (discriminantPolynomial A T c))

theorem doubleCover_irreducible (A T c : K)
    (h32 : (32 : K)≠0) (hA : A≠0) (hT : T≠0) (hc : c≠0)
    (hκ : ActualGraph.κbase A T≠0) :
    Irreducible (doubleCover A T c) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · simp [doubleCover,Polynomial.natDegree_X_pow_sub_C]
  · intro x hx
    have he : x^2 = algebraMap (Polynomial K) (RatFunc K)
        (discriminantPolynomial A T c) := by
      apply sub_eq_zero.mp
      simpa [doubleCover,Polynomial.IsRoot] using hx
    exact actual_discriminant_not_square A T c h32 hA hT hc hκ x he

end Brent.Paper2.Graph
