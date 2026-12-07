import Brent.Paper2.Nonlinear.AdjugatePencilGauge
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Fixed factors in adjugate-coefficient traces can be moved inside
one matrix pencil. These identities are valid for singular factors
over every commutative ring. -/
namespace Brent.Paper2.Nonlinear.Receiving.AdjugateCoefficientTrace
open SpectralCofactorSource
variable {K : Type*} [CommRing K]
local notation "M" => Matrix (Fin 4) (Fin 4) K

theorem coefficient_zero (A B : M) : adjCoeff A B 0=adj4 A := rfl

theorem coefficient_three (A B : M) : adjCoeff A B 3=adj4 B := rfl

theorem adjugate_transpose (A : M) : adj4 A.transpose=(adj4 A).transpose := by
  rw [adj4_eq_adjugate,adj4_eq_adjugate,Matrix.adjugate_transpose]

theorem coefficient_transpose (A B : M) (i : Fin 4) :
    adjCoeff A.transpose B.transpose i=(adjCoeff A B i).transpose := by
  simp only [adjCoeff_as_coefficient]
  have h : A.transpose.map (Polynomial.C : K →+* Polynomial K)+
      (Polynomial.X : Polynomial K) • B.transpose.map Polynomial.C =
      (A.map (Polynomial.C : K →+* Polynomial K)+
        (Polynomial.X : Polynomial K) • B.map Polynomial.C).transpose := rfl
  rw [h,adjugate_transpose] <;> rfl

private theorem adjugate_one : adj4 (1 : M)=1 := by
  rw [adj4_eq_adjugate,Matrix.adjugate_one]

theorem fixed_right (A B C : M) (i : Fin 4) :
    Matrix.trace (adjCoeff A B i*(adj4 C).transpose)=
      Matrix.trace (adjCoeff (A*C.transpose) (B*C.transpose) i) := by
  have h := adjCoeff_gauge (1 : K) (1 : M) C.transpose A B i
  simp only [one_pow,one_smul,one_mul,mul_one,adjugate_one] at h
  rw [h,adjugate_transpose]
  exact Matrix.trace_mul_comm _ _

theorem fixed_left (A C D : M) (i : Fin 4) :
    Matrix.trace (adj4 A*(adjCoeff C D i).transpose)=
      Matrix.trace (adjCoeff (A*C.transpose) (A*D.transpose) i) := by
  have h := adjCoeff_gauge (1 : K) A (1 : M) C.transpose D.transpose i
  simp only [one_pow,one_smul,one_mul,mul_one,adjugate_one] at h
  rw [h,coefficient_transpose]
  exact Matrix.trace_mul_comm _ _

theorem adjugate_product (A B : M) :
    Matrix.trace (adj4 A*(adj4 B).transpose)=
      Matrix.trace (adj4 (A*B.transpose)) := by
  simpa only [coefficient_zero] using fixed_left A B B 0

end Brent.Paper2.Nonlinear.Receiving.AdjugateCoefficientTrace
