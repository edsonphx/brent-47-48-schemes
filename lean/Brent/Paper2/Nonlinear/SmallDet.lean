import Brent.Paper2.Nonlinear.SmallDetCore

/-! The characteristic-quartic specification of the executable formulas.
Import `SmallDetCore` when only small determinants or their coefficients
are needed. The original qualified declaration names are unchanged. -/
namespace Brent.Paper2.Nonlinear.SmallDet
open scoped BigOperators
variable {R : Type*} [CommRing R]

/-- Full symbolic equality, using Laplace expansion of the actual
characteristic polynomial (not evaluation at finitely many points). -/
theorem charpoly_formula (A : Matrix (Fin 4) (Fin 4) R) :
    A.charpoly =
      Polynomial.X^4+Polynomial.C (c3 A)*Polynomial.X^3+
        Polynomial.C (c2 A)*Polynomial.X^2+
        Polynomial.C (c1 A)*Polynomial.X+Polynomial.C (det4 A) := by
  rw [Matrix.charpoly,← det4_eq]
  simp [det4,det3,c1,c2,c3,principal2,Fin.sum_univ_succ,
    Matrix.submatrix_apply,Matrix.charmatrix_apply,Matrix.diagonal_apply,
    Fin.succAbove,Fin.castSucc,Fin.succ]
  ring

theorem coeff_eq (A : Matrix (Fin 4) (Fin 4) R) (i : Fin 5) :
    coeff A i.val=A.charpoly.coeff i.val := by
  rw [charpoly_formula]
  fin_cases i <;> simp [coeff,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]

end Brent.Paper2.Nonlinear.SmallDet
