import Brent.Paper2.Nonlinear.PfaffianPencilCoefficients
import Brent.Paper2.Nonlinear.SmallDetCore

/-! The mixed cofactor coefficients as eighteen scalar products.
This avoids expanding three complete affine determinants when the
original physical receiving pencil is substituted. -/
namespace Brent.Paper2.Nonlinear.PfaffianPencilCoefficients

variable {K : Type*} [Field K] [CharZero K]
local notation "M3" => Matrix (Fin 3) (Fin 3) K
local notation "M4" => Matrix (Fin 4) (Fin 4) K

def mixedDetLinear (A B : M3) : K :=
  B 0 0*A 1 1*A 2 2+A 0 0*B 1 1*A 2 2+A 0 0*A 1 1*B 2 2-
  B 0 0*A 1 2*A 2 1-A 0 0*B 1 2*A 2 1-A 0 0*A 1 2*B 2 1-
  B 0 1*A 1 0*A 2 2-A 0 1*B 1 0*A 2 2-A 0 1*A 1 0*B 2 2+
  B 0 1*A 1 2*A 2 0+A 0 1*B 1 2*A 2 0+A 0 1*A 1 2*B 2 0+
  B 0 2*A 1 0*A 2 1+A 0 2*B 1 0*A 2 1+A 0 2*A 1 0*B 2 1-
  B 0 2*A 1 1*A 2 0-A 0 2*B 1 1*A 2 0-A 0 2*A 1 1*B 2 0

theorem cofactorLinear_apply (A B : M4) (i j : Fin 4) :
    cofactorLinear A B i j=(-1 : K)^((j : Nat)+(i : Nat))*
      mixedDetLinear (A.submatrix j.succAbove i.succAbove)
        (B.submatrix j.succAbove i.succAbove) := by
  simp only [cofactorLinear,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,
    Matrix.adjugate_fin_succ_eq_det_submatrix,← SmallDet.det3_eq,
    SmallDet.det3,mixedDetLinear,Matrix.submatrix_apply,
    Matrix.add_apply,Matrix.sub_apply]
  ring

theorem cofactorQuadratic_apply (A B : M4) (i j : Fin 4) :
    cofactorQuadratic A B i j=(-1 : K)^((j : Nat)+(i : Nat))*
      mixedDetLinear (B.submatrix j.succAbove i.succAbove)
        (A.submatrix j.succAbove i.succAbove) := by
  simp only [cofactorQuadratic,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,
    Matrix.add_apply,Matrix.adjugate_fin_succ_eq_det_submatrix,← SmallDet.det3_eq,
    SmallDet.det3,mixedDetLinear,Matrix.submatrix_apply,
    Matrix.add_apply,Matrix.sub_apply]
  ring

end Brent.Paper2.Nonlinear.PfaffianPencilCoefficients
