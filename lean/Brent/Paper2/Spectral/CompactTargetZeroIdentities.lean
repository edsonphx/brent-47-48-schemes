import Brent.Paper2.Spectral.CompactTargetZeroData
import Brent.Paper2.Spectral.CanonicalTargetPolynomialTransport

/-! Polynomial word, commutation, and graded-trace certificates for target zero. -/
namespace Brent.Paper2.Spectral.CanonicalTargets.CompactZero
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem reindex_product (A T s r : K) (i j : Fin 3) :
    (numerator A T s r i * numerator A T s r j).submatrix
        (finSumFinEquiv : Fin 4 ⊕ Fin 4 ≃ Fin 8) finSumFinEquiv =
      blocks A T s r i * blocks A T s r j := by
  let e : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv
  rw [← Matrix.submatrix_mul_equiv _ _ e e e, reindex_numerator, reindex_numerator]

theorem numerator_commute (A T s r : K) (i j : Fin 3) :
    Commute (numerator A T s r i) (numerator A T s r j) := by
  have ordered (i j : Fin 3) (hij : i < j) :
      Commute (numerator A T s r i) (numerator A T s r j) := by
    fin_cases i <;> fin_cases j <;> norm_num at hij
    all_goals
      change _ * _ = _ * _
      apply eq_of_reindex
      rw [reindex_product, reindex_product]
      simp only [blocks]
      simp only [Matrix.fromBlocks_multiply, mul_zero, zero_mul, zero_add, add_zero]
      ext a b
      rcases a with a | a <;> rcases b with b | b <;>
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.mul_apply, Fin.sum_univ_four, Matrix.neg_apply,
          Matrix.zero_apply] <;>
        fin_cases a <;> fin_cases b <;>
        simp [K0, K1, K2] <;> ring
  rcases lt_trichotomy i j with hij | hij | hij
  · exact ordered i j hij
  · subst j
    exact Commute.refl _
  · exact (ordered j i hij).symm

theorem numerator_words (A T s r : K) (j : Fin 3) :
    denom A T s r 0 • polynomialExtra (numerator A T s r) j =
      ∑ i : Fin 3, relation A T s r 0 i j •
        polynomialBase (D A T s r) (numerator A T s r) i := by
  apply eq_of_reindex
  fin_cases j <;>
    simp [polynomialExtra, polynomialBase, Fin.sum_univ_three,
      Matrix.submatrix_add, Matrix.submatrix_smul,
      Matrix.submatrix_one_equiv, reindex_product, reindex_numerator]
  all_goals
    simp only [blocks]
    simp only [Matrix.fromBlocks_multiply, mul_zero, zero_mul, zero_add, add_zero]
    ext a b
    rcases a with a | a <;> rcases b with b | b <;>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.mul_apply, Fin.sum_univ_four, Matrix.neg_apply,
        Matrix.zero_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply] <;>
      fin_cases a <;> fin_cases b <;>
      simp [K0, K1, K2, D, relation, denom] <;> ring

theorem numerator_trace (A T s r : K) :
    (numerator A T s r 0 * grading).trace = 0 := by
  simp only [Matrix.trace, grading, Matrix.mul_diagonal, Fin.sum_univ_succ,
    Fin.sum_univ_zero, add_zero]
  simp [numerator, blocks, Matrix.submatrix_apply, K0, Matrix.fromBlocks,
    finSumFinEquiv, Fin.addCases]
  ring

end Brent.Paper2.Spectral.CanonicalTargets.CompactZero
