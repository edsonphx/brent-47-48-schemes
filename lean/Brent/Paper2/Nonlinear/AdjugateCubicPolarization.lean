import Brent.Paper2.Nonlinear.AdjugateCoefficientTrace
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Cubic polarization of a four-by-four adjugate pencil. The factor two
is retained, so these formulas include rings of characteristic two. -/
namespace Brent.Paper2.Nonlinear.Receiving.AdjugateCubicPolarization
open SpectralCofactorSource AdjugateCoefficientTrace
variable {K : Type*} [CommRing K]
local notation "M4" => Matrix (Fin 4) (Fin 4) K

private theorem at_one (A B : M4) :
    adj4 (A+B)=adj4 A+adjCoeff A B 1+adjCoeff A B 2+adj4 B := by
  simpa [Fin.sum_univ_four,coefficient_zero,coefficient_three,add_assoc]
    using adj_expand A B (1 : K)

private theorem at_neg_one (A B : M4) :
    adj4 (A-B)=adj4 A-adjCoeff A B 1+adjCoeff A B 2-adj4 B := by
  have h := adj_expand A B (-1 : K)
  norm_num [Fin.sum_univ_four,coefficient_zero,coefficient_three,
    sub_eq_add_neg,add_assoc] at h
  simpa only [sub_eq_add_neg,add_assoc] using h

theorem coefficient_one (A B : M4) :
    (2 : K) • adjCoeff A B 1=adj4 (A+B)-adj4 (A-B)-(2 : K) • adj4 B := by
  rw [at_one,at_neg_one]
  module

theorem coefficient_two (A B : M4) :
    (2 : K) • adjCoeff A B 2=adj4 (A+B)+adj4 (A-B)-(2 : K) • adj4 A := by
  rw [at_one,at_neg_one]
  module

theorem trace_coefficient_one (A B : M4) :
    2*Matrix.trace (adjCoeff A B 1)=
      Matrix.trace (adj4 (A+B))-Matrix.trace (adj4 (A-B))-2*Matrix.trace (adj4 B) := by
  simpa only [Matrix.trace_smul,Matrix.trace_sub,smul_eq_mul]
    using congrArg (fun M : M4 => Matrix.trace M) (coefficient_one A B)

theorem trace_coefficient_two (A B : M4) :
    2*Matrix.trace (adjCoeff A B 2)=
      Matrix.trace (adj4 (A+B))+Matrix.trace (adj4 (A-B))-2*Matrix.trace (adj4 A) := by
  simpa only [Matrix.trace_smul,Matrix.trace_add,Matrix.trace_sub,smul_eq_mul]
    using congrArg (fun M : M4 => Matrix.trace M) (coefficient_two A B)

end Brent.Paper2.Nonlinear.Receiving.AdjugateCubicPolarization
