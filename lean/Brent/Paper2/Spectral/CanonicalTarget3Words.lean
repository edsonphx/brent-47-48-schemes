import Brent.Paper2.Spectral.CanonicalTarget3Data
import Brent.Paper2.Spectral.CanonicalTargetPolynomialTransport

namespace Brent.Paper2.Spectral.CanonicalTargets.Compact3
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]

private theorem fin8_ext {α : Type*} {f g : Fin 8 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) (h3 : f 3 = g 3)
    (h4 : f 4 = g 4) (h5 : f 5 = g 5) (h6 : f 6 = g 6) (h7 : f 7 = g 7) : f = g := by
  funext i
  fin_cases i <;> assumption

private theorem special_words (d q n : K) (X : Fin 3 → M (K := K))
    (ha : X 0 * X 0 = X 2 * X 2)
    (hb : X 1 * X 1 = d^2 • 1 + (2*d) • X 0 + X 2 * X 2)
    (hc : q • (X 1 * X 2) = n • (d • X 0 + X 2 * X 2))
    (j : Fin 3) :
    q • polynomialExtra X j =
      ∑ i : Fin 3, (!![0,q,0; n,2*q,0; n,q,q] : Matrix (Fin 3) (Fin 3) K) i j •
        polynomialBase d X i := by
  fin_cases j
  · simpa [polynomialExtra,polynomialBase,Fin.sum_univ_succ,smul_add] using hc
  · simp only [Fin.sum_univ_three]
    change q • (X 1 * X 1) =
      q • (d^2 • (1 : M (K := K))) + (2*q) • (d • X 0) + q • (X 2 * X 2)
    rw [hb,smul_add,smul_add]
    have hs : q * (2*d) = (2*q) * d := by ring
    simp only [smul_smul,hs]
  · simpa [polynomialExtra,polynomialBase,Fin.sum_univ_succ] using
      congrArg (fun Z : M (K := K) => q • Z) ha


def wordNumerator (A T s r : K) : K :=
  (A + T^2)*(r*s+1)-T*(A+1)*(r+s)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem square_eq_row0 (A T s r : K) :
    (K0 A T s r * K0 A T s r) (0 : Fin 8) = (K2 A T s r * K2 A T s r) (0 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [K0,K2,D] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem square_eq_row1 (A T s r : K) :
    (K0 A T s r * K0 A T s r) (1 : Fin 8) = (K2 A T s r * K2 A T s r) (1 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [K0,K2,D] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem square_eq_row2 (A T s r : K) :
    (K0 A T s r * K0 A T s r) (2 : Fin 8) = (K2 A T s r * K2 A T s r) (2 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [K0,K2,D] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem square_eq_row3 (A T s r : K) :
    (K0 A T s r * K0 A T s r) (3 : Fin 8) = (K2 A T s r * K2 A T s r) (3 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [K0,K2,D] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem square_eq_row4 (A T s r : K) :
    (K0 A T s r * K0 A T s r) (4 : Fin 8) = (K2 A T s r * K2 A T s r) (4 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [K0,K2,D] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem square_eq_row5 (A T s r : K) :
    (K0 A T s r * K0 A T s r) (5 : Fin 8) = (K2 A T s r * K2 A T s r) (5 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [K0,K2,D] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem square_eq_row6 (A T s r : K) :
    (K0 A T s r * K0 A T s r) (6 : Fin 8) = (K2 A T s r * K2 A T s r) (6 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [K0,K2,D] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem square_eq_row7 (A T s r : K) :
    (K0 A T s r * K0 A T s r) (7 : Fin 8) = (K2 A T s r * K2 A T s r) (7 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [K0,K2,D] <;> ring

theorem square_eq (A T s r : K) :
    K0 A T s r * K0 A T s r = K2 A T s r * K2 A T s r := by
  exact fin8_ext
    (square_eq_row0 A T s r)     (square_eq_row1 A T s r)
    (square_eq_row2 A T s r)     (square_eq_row3 A T s r)
    (square_eq_row4 A T s r)     (square_eq_row5 A T s r)
    (square_eq_row6 A T s r)     (square_eq_row7 A T s r)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem square_one_row0 (A T s r : K) :
    (K1 A T s r * K1 A T s r) (0 : Fin 8) = ((D A T s r)^2 • (1 : M (K := K)) +
      (2*D A T s r) • K0 A T s r + K2 A T s r * K2 A T s r) (0 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [K0,K1,K2,D] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem square_one_row1 (A T s r : K) :
    (K1 A T s r * K1 A T s r) (1 : Fin 8) = ((D A T s r)^2 • (1 : M (K := K)) +
      (2*D A T s r) • K0 A T s r + K2 A T s r * K2 A T s r) (1 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [K0,K1,K2,D] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem square_one_row2 (A T s r : K) :
    (K1 A T s r * K1 A T s r) (2 : Fin 8) = ((D A T s r)^2 • (1 : M (K := K)) +
      (2*D A T s r) • K0 A T s r + K2 A T s r * K2 A T s r) (2 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [K0,K1,K2,D] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem square_one_row3 (A T s r : K) :
    (K1 A T s r * K1 A T s r) (3 : Fin 8) = ((D A T s r)^2 • (1 : M (K := K)) +
      (2*D A T s r) • K0 A T s r + K2 A T s r * K2 A T s r) (3 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [K0,K1,K2,D] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem square_one_row4 (A T s r : K) :
    (K1 A T s r * K1 A T s r) (4 : Fin 8) = ((D A T s r)^2 • (1 : M (K := K)) +
      (2*D A T s r) • K0 A T s r + K2 A T s r * K2 A T s r) (4 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [K0,K1,K2,D] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem square_one_row5 (A T s r : K) :
    (K1 A T s r * K1 A T s r) (5 : Fin 8) = ((D A T s r)^2 • (1 : M (K := K)) +
      (2*D A T s r) • K0 A T s r + K2 A T s r * K2 A T s r) (5 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [K0,K1,K2,D] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem square_one_row6 (A T s r : K) :
    (K1 A T s r * K1 A T s r) (6 : Fin 8) = ((D A T s r)^2 • (1 : M (K := K)) +
      (2*D A T s r) • K0 A T s r + K2 A T s r * K2 A T s r) (6 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [K0,K1,K2,D] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem square_one_row7 (A T s r : K) :
    (K1 A T s r * K1 A T s r) (7 : Fin 8) = ((D A T s r)^2 • (1 : M (K := K)) +
      (2*D A T s r) • K0 A T s r + K2 A T s r * K2 A T s r) (7 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [K0,K1,K2,D] <;> ring

theorem square_one (A T s r : K) :
    K1 A T s r * K1 A T s r = (D A T s r)^2 • (1 : M (K := K)) +
      (2*D A T s r) • K0 A T s r + K2 A T s r * K2 A T s r := by
  exact fin8_ext
    (square_one_row0 A T s r)     (square_one_row1 A T s r)
    (square_one_row2 A T s r)     (square_one_row3 A T s r)
    (square_one_row4 A T s r)     (square_one_row5 A T s r)
    (square_one_row6 A T s r)     (square_one_row7 A T s r)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem cross_word_row0 (A T s r : K) :
    (denom A T s r 3 • (K1 A T s r * K2 A T s r)) (0 : Fin 8) = (wordNumerator A T s r •
      (D A T s r • K0 A T s r + K2 A T s r * K2 A T s r)) (0 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [K0,K1,K2,D,denom,wordNumerator] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem cross_word_row1 (A T s r : K) :
    (denom A T s r 3 • (K1 A T s r * K2 A T s r)) (1 : Fin 8) = (wordNumerator A T s r •
      (D A T s r • K0 A T s r + K2 A T s r * K2 A T s r)) (1 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [K0,K1,K2,D,denom,wordNumerator] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem cross_word_row2 (A T s r : K) :
    (denom A T s r 3 • (K1 A T s r * K2 A T s r)) (2 : Fin 8) = (wordNumerator A T s r •
      (D A T s r • K0 A T s r + K2 A T s r * K2 A T s r)) (2 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [K0,K1,K2,D,denom,wordNumerator] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem cross_word_row3 (A T s r : K) :
    (denom A T s r 3 • (K1 A T s r * K2 A T s r)) (3 : Fin 8) = (wordNumerator A T s r •
      (D A T s r • K0 A T s r + K2 A T s r * K2 A T s r)) (3 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [K0,K1,K2,D,denom,wordNumerator] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem cross_word_row4 (A T s r : K) :
    (denom A T s r 3 • (K1 A T s r * K2 A T s r)) (4 : Fin 8) = (wordNumerator A T s r •
      (D A T s r • K0 A T s r + K2 A T s r * K2 A T s r)) (4 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [K0,K1,K2,D,denom,wordNumerator] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem cross_word_row5 (A T s r : K) :
    (denom A T s r 3 • (K1 A T s r * K2 A T s r)) (5 : Fin 8) = (wordNumerator A T s r •
      (D A T s r • K0 A T s r + K2 A T s r * K2 A T s r)) (5 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [K0,K1,K2,D,denom,wordNumerator] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem cross_word_row6 (A T s r : K) :
    (denom A T s r 3 • (K1 A T s r * K2 A T s r)) (6 : Fin 8) = (wordNumerator A T s r •
      (D A T s r • K0 A T s r + K2 A T s r * K2 A T s r)) (6 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [K0,K1,K2,D,denom,wordNumerator] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem cross_word_row7 (A T s r : K) :
    (denom A T s r 3 • (K1 A T s r * K2 A T s r)) (7 : Fin 8) = (wordNumerator A T s r •
      (D A T s r • K0 A T s r + K2 A T s r * K2 A T s r)) (7 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [K0,K1,K2,D,denom,wordNumerator] <;> ring

theorem cross_word (A T s r : K) :
    denom A T s r 3 • (K1 A T s r * K2 A T s r) = wordNumerator A T s r •
      (D A T s r • K0 A T s r + K2 A T s r * K2 A T s r) := by
  exact fin8_ext
    (cross_word_row0 A T s r)     (cross_word_row1 A T s r)
    (cross_word_row2 A T s r)     (cross_word_row3 A T s r)
    (cross_word_row4 A T s r)     (cross_word_row5 A T s r)
    (cross_word_row6 A T s r)     (cross_word_row7 A T s r)

private theorem relation_eq (A T s r : K) :
    relation A T s r 3 =
      !![0,denom A T s r 3,0;
        wordNumerator A T s r,2*denom A T s r 3,0;
        wordNumerator A T s r,denom A T s r 3,denom A T s r 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [relation,denom,wordNumerator] <;> ring

theorem numerator_words (A T s r : K) (j : Fin 3) :
    denom A T s r 3 • polynomialExtra (numerator A T s r) j =
      ∑ i : Fin 3, relation A T s r 3 i j •
        polynomialBase (D A T s r) (numerator A T s r) i := by
  rw [relation_eq]
  apply special_words
  · exact square_eq A T s r
  · exact square_one A T s r
  · exact cross_word A T s r


end Brent.Paper2.Spectral.CanonicalTargets.Compact3
