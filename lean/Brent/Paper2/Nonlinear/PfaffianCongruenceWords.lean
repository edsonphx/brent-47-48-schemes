import Brent.Paper2.Nonlinear.PfaffianAdjugate
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Pfaffian adjugates pulled through an arbitrary four-by-four
congruence.  The formulas are polynomial and require no invertibility.
They remove repeated Gram factors from the original tangent words. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Brent.Paper2.Nonlinear.PfaffianCongruenceWords
open SkewProduct
open scoped BigOperators
variable {R : Type*} [CommRing R]
local notation "M" => Matrix (Fin 4) (Fin 4) R

def entries (A : M) : Fin 6 → R :=
  ![A 0 1, A 0 2, A 0 3, A 1 2, A 1 3, A 2 3]
def padj (A : M) : M := PfaffianAdjugate.adj (entries A)

theorem padj_transpose (A : M) : (padj A).transpose = -padj A := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [padj, PfaffianAdjugate.adj, PfaffianAdjugate.star, skew,
      Matrix.transpose_apply, Matrix.neg_apply]

theorem pull_left (A : M) (o : Fin 6 → R) :
    A * padj (A.transpose * skew o * A) =
      PfaffianAdjugate.adj o * A.adjugate.transpose := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [padj, entries, PfaffianAdjugate.adj, PfaffianAdjugate.star, skew,
      Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ,
      Matrix.adjugate_fin_succ_eq_det_submatrix, ← SmallDet.det3_eq,
      SmallDet.det3, Matrix.submatrix_apply, Fin.succAbove, Fin.castSucc, Fin.succ] <;>
    ring

/-- The complementary compound identity follows from the linear
pull-through formula. No determinant or Pfaffian is cancelled. -/
theorem adjugate_congruence (A : M) (o : Fin 6 → R) :
    A.adjugate * PfaffianAdjugate.adj o * A.adjugate.transpose =
      A.det • padj (A.transpose * skew o * A) := by
  calc
    _ = A.adjugate * (PfaffianAdjugate.adj o * A.adjugate.transpose) := by
      rw [mul_assoc]
    _ = A.adjugate * (A * padj (A.transpose * skew o * A)) := by
      rw [pull_left]
    _ = (A.adjugate * A) * padj (A.transpose * skew o * A) :=
      (mul_assoc A.adjugate A (padj (A.transpose * skew o * A))).symm
    _ = _ := by rw [Matrix.adjugate_mul,Matrix.smul_mul,one_mul]

theorem pull_transpose (A : M) (o : Fin 6 → R) :
    padj (A.transpose * skew o * A) * A.transpose =
      A.adjugate * PfaffianAdjugate.adj o := by
  have h := congrArg Matrix.transpose (pull_left A o)
  have ho : (PfaffianAdjugate.adj o).transpose = -PfaffianAdjugate.adj o := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [PfaffianAdjugate.adj, PfaffianAdjugate.star, skew,
        Matrix.transpose_apply, Matrix.neg_apply]
  apply neg_injective
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose,
    padj_transpose, ho, neg_mul, mul_neg] using h

theorem pull_right (A : M) (o : Fin 6 → R) :
    padj (A.transpose * skew o * A) * A.transpose * skew o =
      pf o • A.adjugate := by
  rw [pull_transpose, mul_assoc, PfaffianAdjugate.right,
    Matrix.mul_smul, mul_one]

theorem pf_congruence (A : M) (o : Fin 6 → R) :
    pf (entries (A.transpose * skew o * A)) = A.det * pf o := by
  rw [← SmallDet.det4_eq]
  simp [entries, pf, skew, SmallDet.det4, SmallDet.det3,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
    Fin.sum_univ_succ, Fin.succAbove, Fin.castSucc, Fin.succ]
  ring

end Brent.Paper2.Nonlinear.PfaffianCongruenceWords
