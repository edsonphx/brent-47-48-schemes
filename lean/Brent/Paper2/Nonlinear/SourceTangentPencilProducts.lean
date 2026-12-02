import Brent.Paper2.Nonlinear.SourceTangentPencilWords
import Brent.Paper2.Nonlinear.SourceTangentRemainder
import Brent.Paper2.Nonlinear.PfaffianPencilCoefficients
import Mathlib.Tactic.LinearCombination

/-! Coefficients of the original Pfaffian-weighted reference inverse.
The identities hold at every physical source, without reference or donor
invertibility. They remove repeated cubic-adjugate products from tangent words. -/
namespace Brent.Paper2.Nonlinear.Receiving.SourceTangentRemainder
open PhysicalSource SourceTangentAtZero
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

private theorem reference_product (b : Base K) (M : M4 (K := K)) :
    (M*SourceTangentAtZero.adj (M.transpose*omega b*M))*
        (M.transpose*omega b) =
      SourceTangentAtZero.pf (M.transpose*omega b*M) • (1 : M4 (K := K)) := by
  rw [omega_skew]
  change (M*PfaffianCongruenceWords.padj
      (M.transpose*SkewProduct.skew (omegaEntries b)*M))*
      (M.transpose*SkewProduct.skew (omegaEntries b)) =
    SkewProduct.pf (PfaffianCongruenceWords.entries
      (M.transpose*SkewProduct.skew (omegaEntries b)*M)) • (1 : M4 (K := K))
  rw [PfaffianCongruenceWords.pf_congruence]
  calc
    _ = M*(PfaffianCongruenceWords.padj
        (M.transpose*SkewProduct.skew (omegaEntries b)*M)*
          M.transpose*SkewProduct.skew (omegaEntries b)) := by
      simp only [mul_assoc]
    _ = M*(SkewProduct.pf (omegaEntries b) • M.adjugate) := by
      rw [PfaffianCongruenceWords.pull_right]
    _ = _ := by
      simp only [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, mul_comm]

theorem adjugate_pencil_binding (b : Base K) (x : K) :
    adjugate0 b+x • adjugate1 b+x^2 • adjugate2 b+x^3 • adjugate3 b =
      (receiver b 0+x • receiver b 1)*SourceTangentAtZero.adj
        ((receiver b 0+x • receiver b 1).transpose*omega b*
          (receiver b 0+x • receiver b 1)) := by
  have h := (PfaffianPencilCoefficients.left_pencil
    (receiver b 0) (receiver b 1) (omegaEntries b) x).trans
      (PfaffianCongruenceWords.pull_left
        (receiver b 0+x • receiver b 1) (omegaEntries b)).symm
  simpa only [PfaffianPencilCoefficients.leftZero,
    PfaffianPencilCoefficients.leftLinear,
    PfaffianPencilCoefficients.leftQuadratic,
    PfaffianPencilCoefficients.leftCubic,
    PfaffianPencilCoefficients.gramZero,
    PfaffianPencilCoefficients.gramLinear,
    PfaffianPencilCoefficients.gramQuadratic,
    ← omega_skew, adjugate0, adjugate1, adjugate2, adjugate3,
    gram0, gram1, gram2, row, add_comm, add_left_comm, add_assoc] using h

theorem adjugate_pencil_product (b : Base K) (x : K) :
    (adjugate0 b+x • adjugate1 b+x^2 • adjugate2 b+x^3 • adjugate3 b)*
      (row b 0+x • row b 1) =
    (pfaffianCoefficient b 0+x*pfaffianCoefficient b 1+
      x^2*pfaffianCoefficient b 2+x^3*pfaffianCoefficient b 3+
      x^4*pfaffianCoefficient b 4) • (1 : M4 (K := K)) := by
  have he := adjugate_pencil_binding b x
  have hr : row b 0+x • row b 1 =
      (receiver b 0+x • receiver b 1).transpose*omega b := by
    simp only [row, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.add_mul, Matrix.smul_mul]
  have hg :
      (receiver b 0+x • receiver b 1).transpose*omega b*
        (receiver b 0+x • receiver b 1) =
      gram0 b+x • gram1 b+x^2 • gram2 b := by
    simp only [gram0, gram1, gram2, row, Matrix.transpose_add,
      Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]
    module
  rw [he, hr, reference_product, hg]
  congr 1
  simp only [SourceTangentAtZero.pf, mixed, pfaffianCoefficient,
    SkewProduct.pf, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.isValue]
  ring

private theorem product_residual (b : Base K) (x : K) (i j : Fin 4) :
    x*((adjugate0 b*row b 1+adjugate1 b*row b 0-
        pfaffianCoefficient b 1 • (1 : M4 (K := K))) i j)+
    x^2*((adjugate1 b*row b 1+adjugate2 b*row b 0-
        pfaffianCoefficient b 2 • (1 : M4 (K := K))) i j)+
    x^3*((adjugate2 b*row b 1+adjugate3 b*row b 0-
        pfaffianCoefficient b 3 • (1 : M4 (K := K))) i j)=0 := by
  have h := congrArg (fun M : M4 (K := K) => M i j)
    (adjugate_pencil_product b x)
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, adjugate0_row0, adjugate3_row1,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul]
  have h0 : pfaffianCoefficient b 0=SourceTangentAtZero.pf (gram0 b) := rfl
  have h4 : pfaffianCoefficient b 4=SourceTangentAtZero.pf (gram2 b) := rfl
  rw [h0, h4] at h
  linear_combination h

theorem adjugate_row_coefficient_one (b : Base K) :
    adjugate0 b*row b 1+adjugate1 b*row b 0 =
      pfaffianCoefficient b 1 • (1 : M4 (K := K)) := by
  ext i j
  have h1 := product_residual b 1 i j
  have hm := product_residual b (-1) i j
  have h2 := product_residual b 2 i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul] at h1 hm h2 ⊢
  linear_combination h1-hm/3-h2/6

theorem adjugate_row_coefficient_two (b : Base K) :
    adjugate1 b*row b 1+adjugate2 b*row b 0 =
      pfaffianCoefficient b 2 • (1 : M4 (K := K)) := by
  ext i j
  have h1 := product_residual b 1 i j
  have hm := product_residual b (-1) i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul] at h1 hm ⊢
  linear_combination (h1+hm)/2

theorem adjugate_row_coefficient_three (b : Base K) :
    adjugate2 b*row b 1+adjugate3 b*row b 0 =
      pfaffianCoefficient b 3 • (1 : M4 (K := K)) := by
  ext i j
  have h1 := product_residual b 1 i j
  have hm := product_residual b (-1) i j
  have h2 := product_residual b 2 i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul] at h1 hm h2 ⊢
  linear_combination h2/6-h1/2-hm/6

/-- The row relation exposes the top polynomial resolvent coefficient.
The Pfaffian scalar is retained even at singular references. -/
theorem adjugate2_row1_polynomial (b : Base K) (X : M4 (K := K))
    (hX : row b 0=row b 1*X) :
    adjugate2 b*row b 1 =
      pfaffianCoefficient b 3 • (1 : M4 (K := K))-
        pfaffianCoefficient b 4 • X := by
  have he : adjugate3 b*row b 0=pfaffianCoefficient b 4 • X := by
    rw [hX, ← mul_assoc, adjugate3_row1, Matrix.smul_mul, one_mul]
    rfl
  have h := adjugate_row_coefficient_three b
  rw [he] at h
  exact eq_sub_of_add_eq h

theorem adjugate1_row1_polynomial (b : Base K) (X : M4 (K := K))
    (hX : row b 0=row b 1*X) :
    adjugate1 b*row b 1 =
      pfaffianCoefficient b 2 • (1 : M4 (K := K))-
        pfaffianCoefficient b 3 • X+pfaffianCoefficient b 4 • X^2 := by
  have he : adjugate2 b*row b 0 =
      pfaffianCoefficient b 3 • X-pfaffianCoefficient b 4 • X^2 := by
    rw [hX, ← mul_assoc, adjugate2_row1_polynomial b X hX]
    simp only [Matrix.sub_mul, Matrix.smul_mul, one_mul, pow_two]
  have h := adjugate_row_coefficient_two b
  rw [he] at h
  rw [eq_sub_of_add_eq h]
  abel

theorem adjugate0_row1_polynomial (b : Base K) (X : M4 (K := K))
    (hX : row b 0=row b 1*X) :
    adjugate0 b*row b 1 =
      pfaffianCoefficient b 1 • (1 : M4 (K := K))-
        pfaffianCoefficient b 2 • X+pfaffianCoefficient b 3 • X^2-
        pfaffianCoefficient b 4 • X^3 := by
  have he : adjugate1 b*row b 0 =
      pfaffianCoefficient b 2 • X-pfaffianCoefficient b 3 • X^2+
        pfaffianCoefficient b 4 • X^3 := by
    rw [hX, ← mul_assoc, adjugate1_row1_polynomial b X hX]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul,
      one_mul, pow_succ, pow_zero, mul_one, mul_assoc]
  have h := adjugate_row_coefficient_one b
  rw [he] at h
  rw [eq_sub_of_add_eq h]
  abel

/-- The same coefficient identities give the weighted characteristic
equation of the original row operator, without cancelling its leading scalar. -/
theorem row_operator_quartic (b : Base K) (X : M4 (K := K))
    (hX : row b 0=row b 1*X) :
    pfaffianCoefficient b 0 • (1 : M4 (K := K))-
      pfaffianCoefficient b 1 • X+pfaffianCoefficient b 2 • X^2-
      pfaffianCoefficient b 3 • X^3+pfaffianCoefficient b 4 • X^4=0 := by
  have h := adjugate0_row0 b
  rw [hX, ← mul_assoc, adjugate0_row1_polynomial b X hX] at h
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul,
    one_mul, pow_succ, pow_zero, mul_one, mul_assoc] at h ⊢
  have h0 : pfaffianCoefficient b 0=SourceTangentAtZero.pf (gram0 b) := rfl
  rw [h0]
  rw [← h]
  abel

end Brent.Paper2.Nonlinear.Receiving.SourceTangentRemainder
