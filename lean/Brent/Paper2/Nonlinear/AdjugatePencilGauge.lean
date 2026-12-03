import Brent.Paper2.Nonlinear.AdjugatePencilCoefficients

/-! Gauge transport of the explicit adjugate-pencil coefficients, obtained
by extracting coefficients of the formal polynomial gauge identity. -/
namespace Brent.Paper2.Nonlinear.Receiving.SpectralCofactorSource

variable {K : Type*} [CommRing K]
local notation "M4" => Matrix (Fin 4) (Fin 4) K

private theorem map_smul_gauge {S : Type*} [CommRing S]
    (f : K →+* S) (a : K) (A : M4) :
    (a • A).map f=f a • A.map f := by
  ext i j
  simp only [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,map_mul]

/-- Every explicit adjugate-pencil coefficient transforms under arbitrary
row and column matrices, including singular matrices, over a commutative ring. -/
theorem adjCoeff_gauge (a : K) (D E A B : M4) (i : Fin 4) :
    adjCoeff (a • (D*A*E)) (a • (D*B*E)) i =
      a^3 • (adj4 E*adjCoeff A B i*adj4 D) := by
  have hp :
      (a • (D*A*E)).map (Polynomial.C : K →+* Polynomial K)+
        (Polynomial.X : Polynomial K) • (a • (D*B*E)).map Polynomial.C =
      Polynomial.C a •
        (D.map Polynomial.C*
          (A.map Polynomial.C+(Polynomial.X : Polynomial K) • B.map Polynomial.C)*
          E.map Polynomial.C) := by
    simp only [map_smul_gauge,Matrix.map_mul,mul_add,add_mul,
      Matrix.mul_smul,Matrix.smul_mul,smul_add,smul_smul,
      mul_comm (Polynomial.X : Polynomial K) (Polynomial.C a)]
  rw [adjCoeff_as_coefficient,hp,adj4_gauge,
    ← map_adj4 (Polynomial.C : K →+* Polynomial K) E,
    ← map_adj4 (Polynomial.C : K →+* Polynomial K) D,
    ← map_pow (Polynomial.C : K →+* Polynomial K) a 3,
    adjCoeff_as_coefficient A B i]
  ext j k
  simp only [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,
    Polynomial.coeff_C_mul,Polynomial.coeff_mul_C,Polynomial.finset_sum_coeff]

end Brent.Paper2.Nonlinear.Receiving.SpectralCofactorSource
