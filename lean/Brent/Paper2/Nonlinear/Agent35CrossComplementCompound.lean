import Brent.Paper2.Nonlinear.SpectralCofactorSource

/-! C195-G, equation (5): inverse two-compounds with exactly one
four-dimensional determinant. These identities hold for arbitrary
matrices, before imposing a graph-root equation. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent35CrossComplement
open PhysicalSource SourceAlternating SpectralCofactorSource
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem padj_involution (O : M4 (K:=K)) (hO : O.transpose = -O) :
    padj (padj O) = O := by
  rw [skew_of_transpose O hO]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [padj, entries, PfaffianAdjugate.adj, PfaffianAdjugate.star,
      SkewProduct.skew]

/-- det(A) A⁻¹ W A⁻ᵀ is a quadratic compound, not an expression
of degree six divided by the determinant. -/
theorem inverse_compound (A W : M4 (K:=K)) (hA : A.det ≠ 0)
    (hW : W.transpose = -W) :
    A.det • (inv A * W * (inv A).transpose) =
      padj (A.transpose * padj W * A) := by
  have h := adj_congruence A (padj W) (padj_skew W)
  rw [padj_involution W hW, adj4_inverse A hA, Matrix.transpose_smul] at h
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul] at h
  ext i j
  have hh := congrFun (congrFun h i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at hh ⊢
  apply mul_left_cancel₀ hA
  linear_combination hh

theorem inverse_transpose (A : M4 (K:=K)) (hA : A.det ≠ 0) :
    inv A.transpose = (inv A).transpose := by
  apply inv_of_right
  rw [← Matrix.transpose_mul, inv_left _ hA, Matrix.transpose_one]

/-- The other compound in C195-G, with the transposed inverse
on the left. -/
theorem inverse_compound_transpose (A W : M4 (K:=K)) (hA : A.det ≠ 0)
    (hW : W.transpose = -W) :
    A.det • ((inv A).transpose * W * inv A) =
      padj (A * padj W * A.transpose) := by
  have h := inverse_compound A.transpose W (by
    rw [Matrix.det_transpose]; exact hA) hW
  rw [Matrix.det_transpose, inverse_transpose A hA,
    Matrix.transpose_transpose, Matrix.transpose_transpose] at h
  exact h

/-- Direct coefficients of the complementary compound, without
interpolation or determinant division. -/
def compound0 (A W : M4 (K:=K)) : M4 :=
  padj (A.transpose * padj W * A)

def compound1 (A W : M4 (K:=K)) : M4 :=
  padj (A.transpose * padj W + padj W * A)

theorem compound_expand (A W : M4 (K:=K)) (hW : W.transpose = -W)
    (x : K) :
    padj ((A+x • (1 : M4)).transpose * padj W * (A+x • (1 : M4))) =
      compound0 A W + x • compound1 A W + x^2 • W := by
  rw [skew_of_transpose W hW]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [compound0, compound1, padj, entries, PfaffianAdjugate.adj,
      PfaffianAdjugate.star, SkewProduct.skew, Matrix.transpose_apply,
      Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Fin.sum_univ_succ, smul_eq_mul] <;> ring

theorem compound_transpose_expand (A W : M4 (K:=K))
    (hW : W.transpose = -W) (x : K) :
    padj ((A+x • (1 : M4)) * padj W * (A+x • (1 : M4)).transpose) =
      compound0 A.transpose W + x • compound1 A.transpose W + x^2 • W := by
  have h := compound_expand A.transpose W hW x
  simpa only [Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_one, Matrix.transpose_transpose] using h

/-- The cubic leading coefficient of the monic shifted adjugate
is the identity. The other three coefficients are actual minors. -/
theorem adjCoeff_one (A : M4 (K:=K)) :
    adjCoeff A (1 : M4) 3 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adjCoeff, minorCoeff, SmallDet.det3, Matrix.submatrix_apply,
      Matrix.one_apply, Fin.succAbove, Fin.castSucc, Fin.succ]

theorem adj_shift (A : M4 (K:=K)) (x : K) :
    adj4 (A+x • (1 : M4)) =
      adjCoeff A 1 0 + x • adjCoeff A 1 1 +
        x^2 • adjCoeff A 1 2 + x^3 • (1 : M4) := by
  rw [adj_expand]
  simp [Fin.sum_univ_succ, adjCoeff_one, add_assoc]

end Brent.Paper2.Nonlinear.Receiving.Agent35CrossComplement
