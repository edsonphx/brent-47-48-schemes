import Brent.Paper2.Nonlinear.DonorEvenResolventData
import Mathlib.Tactic.Abel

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

end Brent.Paper2.Nonlinear.Receiving.DonorEvenResolvent
