import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! Executable principal-minor formulas for the characteristic
quartics used by the archived coefficient operators. -/
namespace Brent.Paper2.Nonlinear.SmallDet
open scoped BigOperators
variable {R : Type*} [CommRing R]

def det3 (A : Matrix (Fin 3) (Fin 3) R) : R :=
  A 0 0*A 1 1*A 2 2-A 0 0*A 1 2*A 2 1-
  A 0 1*A 1 0*A 2 2+A 0 1*A 1 2*A 2 0+
  A 0 2*A 1 0*A 2 1-A 0 2*A 1 1*A 2 0

theorem det3_eq (A : Matrix (Fin 3) (Fin 3) R) :
    det3 A=A.det := (Matrix.det_fin_three A).symm

def det4 (A : Matrix (Fin 4) (Fin 4) R) : R :=
  ∑ j : Fin 4, (-1)^j.val*A 0 j*det3 (A.submatrix Fin.succ j.succAbove)

theorem det4_eq (A : Matrix (Fin 4) (Fin 4) R) :
    det4 A=A.det := by
  rw [Matrix.det_succ_row_zero]
  simp only [det4,det3_eq]

def principal2 (A : Matrix (Fin 4) (Fin 4) R) (i j : Fin 4) : R :=
  A i i*A j j-A i j*A j i

def c3 (A : Matrix (Fin 4) (Fin 4) R) : R :=
  -(∑ i : Fin 4,A i i)

def c2 (A : Matrix (Fin 4) (Fin 4) R) : R :=
  principal2 A 0 1+principal2 A 0 2+principal2 A 0 3+
  principal2 A 1 2+principal2 A 1 3+principal2 A 2 3

def c1 (A : Matrix (Fin 4) (Fin 4) R) : R :=
  -(∑ i : Fin 4,det3 (A.submatrix i.succAbove i.succAbove))

def coeff (A : Matrix (Fin 4) (Fin 4) R) (i : Nat) : R :=
  if i=0 then det4 A else if i=1 then c1 A else if i=2 then c2 A
  else if i=3 then c3 A else if i=4 then 1 else 0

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
