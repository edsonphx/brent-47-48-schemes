import Brent.Paper2.Nonlinear.DonorEvenResolventData
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Candidate algebraic bridge for the packed even-resolvent verifier.
The common right matrix is multiplied once, and the scalar contribution
is absorbed as a multiple of the identity. No division or extra
hypotheses are used. Not imported by production pending kernel receipt. -/

namespace Brent.Paper2.Nonlinear.Receiving.DonorEvenResolvent
open PhysicalSource SourceAlternating EtaDivisionData
open DonorResolventSourcePolynomial DonorDivisionResidueQuotient

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem residue_factored (p : Base K) :
    residue p =
      (p.A*p.w*cgDen p) • (quotient p 0*DonorPolynomial.P p 0) -
      ((p.A*p.w*cgNum p) • quotient p 0 +
        (p.A*(p.w+p.z)*cgDen p) • quotient p 1 +
        (reducedScale p*etaDen p) • (1 : M4 (K := K))) *
      DonorPolynomial.P p 1 := by
  unfold residue
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, smul_smul]
  abel


/-- The quotient is linear in its right coefficient array, including
the degenerate values of every physical coordinate. -/
theorem productQuotient_right_smul (j l : Fin 3 → M4 (K := K))
    (x a : K) :
    productQuotient j (fun n => a • l n) x =
      a • productQuotient j l x := by
  simp only [productQuotient, Matrix.mul_smul, smul_add, smul_smul]
  module

theorem productQuotient_right_weighted (j l m : Fin 3 → M4 (K := K))
    (x a b : K) :
    productQuotient j (fun n => a • l n + b • m n) x =
      a • productQuotient j l x + b • productQuotient j m x := by
  simp only [productQuotient, Matrix.mul_add, Matrix.mul_smul,
    smul_add, smul_smul]
  module

/-- Scale and combine the coefficient arrays before constructing the
matrix products. This is the exact algebraic bridge for the compact
DAG, independently of the chosen integer encoding or verifier. -/
theorem residue_factored_coefficients (p : Base K) :
    residue p =
      productQuotient (jCoefficient p)
        (fun n => (p.A*p.w*cgDen p) • lCoefficient p 0 n) p.r *
          DonorPolynomial.P p 0 -
      (productQuotient (jCoefficient p)
        (fun n => (p.A*p.w*cgNum p) • lCoefficient p 0 n +
          (p.A*(p.w+p.z)*cgDen p) • lCoefficient p 1 n) p.r +
        (reducedScale p*etaDen p) • (1 : M4 (K := K))) *
          DonorPolynomial.P p 1 := by
  rw [productQuotient_right_smul, productQuotient_right_weighted,
    Matrix.smul_mul]
  exact residue_factored p

end Brent.Paper2.Nonlinear.Receiving.DonorEvenResolvent
