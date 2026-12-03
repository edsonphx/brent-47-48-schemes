import Brent.Paper2.Nonlinear.AdjugatePencilCoefficients

/-! Exact translation formulas for the adjugate pencil coefficients.
These formulas retain the translating scalar, including at zero. -/
namespace Brent.Paper2.Nonlinear.Receiving.SpectralCofactorSource

variable {K : Type*} [CommRing K]
local notation "M4" => Matrix (Fin 4) (Fin 4) K

def adjugateShiftRemainder (A B : M4) (u : K) : M4 :=
  adjCoeff A B 1+u • adjCoeff A B 2+u^2 • adjCoeff A B 3

theorem adj4_add_smul_remainder (A B : M4) (u : K) :
    adj4 (A+u • B)=adj4 A+u • adjugateShiftRemainder A B u := by
  rw [adj_expand]
  simp [Fin.sum_univ_succ,adjugateShiftRemainder,
    show adjCoeff A B 0=adj4 A from rfl,
    smul_add,smul_smul,pow_succ,mul_assoc,add_assoc]

noncomputable def adjCoeffShiftRemainder (A B D E : M4) (u : K) (i : Fin 4) : M4 :=
  (adjugateShiftRemainder
    (A.map (Polynomial.C : K →+* Polynomial K)+
      (Polynomial.X : Polynomial K) • B.map Polynomial.C)
    (D.map Polynomial.C+(Polynomial.X : Polynomial K) • E.map Polynomial.C)
    (Polynomial.C u)).map (fun p : Polynomial K => p.coeff i.val)

/-- Translating both coefficients by the same scalar changes every
adjugate coefficient by a multiple of that scalar. -/
theorem adjCoeff_add_smul_remainder
    (A B D E : M4) (u : K) (i : Fin 4) :
    adjCoeff (A+u • D) (B+u • E) i =
      adjCoeff A B i+u • adjCoeffShiftRemainder A B D E u i := by
  have hp :
      (A+u • D).map (Polynomial.C : K →+* Polynomial K)+
        (Polynomial.X : Polynomial K) • (B+u • E).map Polynomial.C =
      (A.map Polynomial.C+(Polynomial.X : Polynomial K) • B.map Polynomial.C)+
        Polynomial.C u •
          (D.map Polynomial.C+(Polynomial.X : Polynomial K) • E.map Polynomial.C) := by
    ext j k
    simp only [Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,
      smul_eq_mul,map_add,map_mul]
    ring
  rw [adjCoeff_as_coefficient,hp,adj4_add_smul_remainder,
    adjCoeff_as_coefficient A B i]
  ext j k
  simp only [adjCoeffShiftRemainder,Matrix.map_apply,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul,Polynomial.coeff_add,Polynomial.coeff_C_mul]

end Brent.Paper2.Nonlinear.Receiving.SpectralCofactorSource
