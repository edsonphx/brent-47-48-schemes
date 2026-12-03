import Brent.Paper2.Spectral.CanonicalTarget4Data
import Brent.Paper2.Spectral.CanonicalTargetPolynomialTransport

/-! Polynomial identities for the fourth alternate target.
These certificates can compile independently of the physical reference products.
The square identities are certified before multiplying by the relation denominator. -/

namespace Brent.Paper2.Spectral.CanonicalTargets.Compact4
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]

private theorem fin8_ext {α : Type*} {f g : Fin 8 → α}
    (h0 : f 0 = g 0)
    (h1 : f 1 = g 1)
    (h2 : f 2 = g 2)
    (h3 : f 3 = g 3)
    (h4 : f 4 = g 4)
    (h5 : f 5 = g 5)
    (h6 : f 6 = g 6)
    (h7 : f 7 = g 7)
    : f = g := by
  funext i
  fin_cases i <;> assumption

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem commute01_row0 (A T s r : K) :
    (K0 A T s r * K1 A T s r) (0 : Fin 8) = (K1 A T s r * K0 A T s r) (0 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, zero_add] <;>
    simp [K0, K1] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem commute01_row1 (A T s r : K) :
    (K0 A T s r * K1 A T s r) (1 : Fin 8) = (K1 A T s r * K0 A T s r) (1 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, zero_add] <;>
    simp [K0, K1] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem commute01_row2 (A T s r : K) :
    (K0 A T s r * K1 A T s r) (2 : Fin 8) = (K1 A T s r * K0 A T s r) (2 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, zero_add] <;>
    simp [K0, K1] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem commute01_row3 (A T s r : K) :
    (K0 A T s r * K1 A T s r) (3 : Fin 8) = (K1 A T s r * K0 A T s r) (3 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, zero_add] <;>
    simp [K0, K1] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem commute01_row4 (A T s r : K) :
    (K0 A T s r * K1 A T s r) (4 : Fin 8) = (K1 A T s r * K0 A T s r) (4 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, zero_add] <;>
    simp [K0, K1] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem commute01_row5 (A T s r : K) :
    (K0 A T s r * K1 A T s r) (5 : Fin 8) = (K1 A T s r * K0 A T s r) (5 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, zero_add] <;>
    simp [K0, K1] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem commute01_row6 (A T s r : K) :
    (K0 A T s r * K1 A T s r) (6 : Fin 8) = (K1 A T s r * K0 A T s r) (6 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, zero_add] <;>
    simp [K0, K1] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem commute01_row7 (A T s r : K) :
    (K0 A T s r * K1 A T s r) (7 : Fin 8) = (K1 A T s r * K0 A T s r) (7 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, zero_add] <;>
    simp [K0, K1] <;> ring

private theorem commute01 (A T s r : K) :
    Commute (K0 A T s r) (K1 A T s r) := by
  show K0 A T s r * K1 A T s r = K1 A T s r * K0 A T s r
  apply fin8_ext
  · exact commute01_row0 A T s r
  · exact commute01_row1 A T s r
  · exact commute01_row2 A T s r
  · exact commute01_row3 A T s r
  · exact commute01_row4 A T s r
  · exact commute01_row5 A T s r
  · exact commute01_row6 A T s r
  · exact commute01_row7 A T s r

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem commute02_row0 (A T s r : K) :
    (K0 A T s r * K2 A T s r) (0 : Fin 8) = (K2 A T s r * K0 A T s r) (0 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, zero_add] <;>
    simp [K0, K2] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem commute02_row1 (A T s r : K) :
    (K0 A T s r * K2 A T s r) (1 : Fin 8) = (K2 A T s r * K0 A T s r) (1 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, zero_add] <;>
    simp [K0, K2] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem commute02_row2 (A T s r : K) :
    (K0 A T s r * K2 A T s r) (2 : Fin 8) = (K2 A T s r * K0 A T s r) (2 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, zero_add] <;>
    simp [K0, K2] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem commute02_row3 (A T s r : K) :
    (K0 A T s r * K2 A T s r) (3 : Fin 8) = (K2 A T s r * K0 A T s r) (3 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, zero_add] <;>
    simp [K0, K2] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem commute02_row4 (A T s r : K) :
    (K0 A T s r * K2 A T s r) (4 : Fin 8) = (K2 A T s r * K0 A T s r) (4 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, zero_add] <;>
    simp [K0, K2] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem commute02_row5 (A T s r : K) :
    (K0 A T s r * K2 A T s r) (5 : Fin 8) = (K2 A T s r * K0 A T s r) (5 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, zero_add] <;>
    simp [K0, K2] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem commute02_row6 (A T s r : K) :
    (K0 A T s r * K2 A T s r) (6 : Fin 8) = (K2 A T s r * K0 A T s r) (6 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, zero_add] <;>
    simp [K0, K2] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem commute02_row7 (A T s r : K) :
    (K0 A T s r * K2 A T s r) (7 : Fin 8) = (K2 A T s r * K0 A T s r) (7 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, zero_add] <;>
    simp [K0, K2] <;> ring

private theorem commute02 (A T s r : K) :
    Commute (K0 A T s r) (K2 A T s r) := by
  show K0 A T s r * K2 A T s r = K2 A T s r * K0 A T s r
  apply fin8_ext
  · exact commute02_row0 A T s r
  · exact commute02_row1 A T s r
  · exact commute02_row2 A T s r
  · exact commute02_row3 A T s r
  · exact commute02_row4 A T s r
  · exact commute02_row5 A T s r
  · exact commute02_row6 A T s r
  · exact commute02_row7 A T s r

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem commute12_row0 (A T s r : K) :
    (K1 A T s r * K2 A T s r) (0 : Fin 8) = (K2 A T s r * K1 A T s r) (0 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, zero_add] <;>
    simp [K1, K2] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem commute12_row1 (A T s r : K) :
    (K1 A T s r * K2 A T s r) (1 : Fin 8) = (K2 A T s r * K1 A T s r) (1 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, zero_add] <;>
    simp [K1, K2] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem commute12_row2 (A T s r : K) :
    (K1 A T s r * K2 A T s r) (2 : Fin 8) = (K2 A T s r * K1 A T s r) (2 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, zero_add] <;>
    simp [K1, K2] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem commute12_row3 (A T s r : K) :
    (K1 A T s r * K2 A T s r) (3 : Fin 8) = (K2 A T s r * K1 A T s r) (3 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, zero_add] <;>
    simp [K1, K2] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem commute12_row4 (A T s r : K) :
    (K1 A T s r * K2 A T s r) (4 : Fin 8) = (K2 A T s r * K1 A T s r) (4 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, zero_add] <;>
    simp [K1, K2] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem commute12_row5 (A T s r : K) :
    (K1 A T s r * K2 A T s r) (5 : Fin 8) = (K2 A T s r * K1 A T s r) (5 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, zero_add] <;>
    simp [K1, K2] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem commute12_row6 (A T s r : K) :
    (K1 A T s r * K2 A T s r) (6 : Fin 8) = (K2 A T s r * K1 A T s r) (6 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, zero_add] <;>
    simp [K1, K2] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem commute12_row7 (A T s r : K) :
    (K1 A T s r * K2 A T s r) (7 : Fin 8) = (K2 A T s r * K1 A T s r) (7 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, zero_add] <;>
    simp [K1, K2] <;> ring

private theorem commute12 (A T s r : K) :
    Commute (K1 A T s r) (K2 A T s r) := by
  show K1 A T s r * K2 A T s r = K2 A T s r * K1 A T s r
  apply fin8_ext
  · exact commute12_row0 A T s r
  · exact commute12_row1 A T s r
  · exact commute12_row2 A T s r
  · exact commute12_row3 A T s r
  · exact commute12_row4 A T s r
  · exact commute12_row5 A T s r
  · exact commute12_row6 A T s r
  · exact commute12_row7 A T s r

theorem commutation_polynomial (A T s r : K) (i j : Fin 3) :
    Commute (numerator A T s r i) (numerator A T s r j) := by
  fin_cases i <;> fin_cases j
  · exact Commute.refl _
  · exact commute01 A T s r
  · exact commute02 A T s r
  · exact (commute01 A T s r).symm
  · exact Commute.refl _
  · exact commute12 A T s r
  · exact (commute02 A T s r).symm
  · exact (commute12 A T s r).symm
  · exact Commute.refl _

private def N (A T s r : K) : K := T*(A+1)*(r*s+1) - (A+T^2)*(r+s)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem square0_row0 (A T s r : K) :
    (K0 A T s r * K0 A T s r) (0 : Fin 8) = (K2 A T s r * K2 A T s r) (0 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, zero_add] <;>
    simp [K0, K2] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem square0_row1 (A T s r : K) :
    (K0 A T s r * K0 A T s r) (1 : Fin 8) = (K2 A T s r * K2 A T s r) (1 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, zero_add] <;>
    simp [K0, K2] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem square0_row2 (A T s r : K) :
    (K0 A T s r * K0 A T s r) (2 : Fin 8) = (K2 A T s r * K2 A T s r) (2 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, zero_add] <;>
    simp [K0, K2] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem square0_row3 (A T s r : K) :
    (K0 A T s r * K0 A T s r) (3 : Fin 8) = (K2 A T s r * K2 A T s r) (3 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, zero_add] <;>
    simp [K0, K2] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem square0_row4 (A T s r : K) :
    (K0 A T s r * K0 A T s r) (4 : Fin 8) = (K2 A T s r * K2 A T s r) (4 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, zero_add] <;>
    simp [K0, K2] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem square0_row5 (A T s r : K) :
    (K0 A T s r * K0 A T s r) (5 : Fin 8) = (K2 A T s r * K2 A T s r) (5 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, zero_add] <;>
    simp [K0, K2] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem square0_row6 (A T s r : K) :
    (K0 A T s r * K0 A T s r) (6 : Fin 8) = (K2 A T s r * K2 A T s r) (6 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, zero_add] <;>
    simp [K0, K2] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem square0_row7 (A T s r : K) :
    (K0 A T s r * K0 A T s r) (7 : Fin 8) = (K2 A T s r * K2 A T s r) (7 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, zero_add] <;>
    simp [K0, K2] <;> ring

private theorem square0 (A T s r : K) :
    K0 A T s r * K0 A T s r =
      K2 A T s r * K2 A T s r := by
  apply fin8_ext
  · exact square0_row0 A T s r
  · exact square0_row1 A T s r
  · exact square0_row2 A T s r
  · exact square0_row3 A T s r
  · exact square0_row4 A T s r
  · exact square0_row5 A T s r
  · exact square0_row6 A T s r
  · exact square0_row7 A T s r

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem square1_row0 (A T s r : K) :
    (K1 A T s r * K1 A T s r) (0 : Fin 8) = ((D A T s r)^2 • 1 + (2 * D A T s r) • K0 A T s r + K2 A T s r * K2 A T s r) (0 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, zero_add] <;>
    simp [K0, K1, K2, D, Matrix.one_apply] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem square1_row1 (A T s r : K) :
    (K1 A T s r * K1 A T s r) (1 : Fin 8) = ((D A T s r)^2 • 1 + (2 * D A T s r) • K0 A T s r + K2 A T s r * K2 A T s r) (1 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, zero_add] <;>
    simp [K0, K1, K2, D, Matrix.one_apply] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem square1_row2 (A T s r : K) :
    (K1 A T s r * K1 A T s r) (2 : Fin 8) = ((D A T s r)^2 • 1 + (2 * D A T s r) • K0 A T s r + K2 A T s r * K2 A T s r) (2 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, zero_add] <;>
    simp [K0, K1, K2, D, Matrix.one_apply] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem square1_row3 (A T s r : K) :
    (K1 A T s r * K1 A T s r) (3 : Fin 8) = ((D A T s r)^2 • 1 + (2 * D A T s r) • K0 A T s r + K2 A T s r * K2 A T s r) (3 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, zero_add] <;>
    simp [K0, K1, K2, D, Matrix.one_apply] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem square1_row4 (A T s r : K) :
    (K1 A T s r * K1 A T s r) (4 : Fin 8) = ((D A T s r)^2 • 1 + (2 * D A T s r) • K0 A T s r + K2 A T s r * K2 A T s r) (4 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, zero_add] <;>
    simp [K0, K1, K2, D, Matrix.one_apply] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem square1_row5 (A T s r : K) :
    (K1 A T s r * K1 A T s r) (5 : Fin 8) = ((D A T s r)^2 • 1 + (2 * D A T s r) • K0 A T s r + K2 A T s r * K2 A T s r) (5 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, zero_add] <;>
    simp [K0, K1, K2, D, Matrix.one_apply] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem square1_row6 (A T s r : K) :
    (K1 A T s r * K1 A T s r) (6 : Fin 8) = ((D A T s r)^2 • 1 + (2 * D A T s r) • K0 A T s r + K2 A T s r * K2 A T s r) (6 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, zero_add] <;>
    simp [K0, K1, K2, D, Matrix.one_apply] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem square1_row7 (A T s r : K) :
    (K1 A T s r * K1 A T s r) (7 : Fin 8) = ((D A T s r)^2 • 1 + (2 * D A T s r) • K0 A T s r + K2 A T s r * K2 A T s r) (7 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, zero_add] <;>
    simp [K0, K1, K2, D, Matrix.one_apply] <;> ring

private theorem square1 (A T s r : K) :
    K1 A T s r * K1 A T s r =
      (D A T s r)^2 • 1 + (2 * D A T s r) • K0 A T s r + K2 A T s r * K2 A T s r := by
  apply fin8_ext
  · exact square1_row0 A T s r
  · exact square1_row1 A T s r
  · exact square1_row2 A T s r
  · exact square1_row3 A T s r
  · exact square1_row4 A T s r
  · exact square1_row5 A T s r
  · exact square1_row6 A T s r
  · exact square1_row7 A T s r

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem mixed12_row0 (A T s r : K) :
    (denom A T s r 4 • (K1 A T s r * K2 A T s r)) (0 : Fin 8) = (N A T s r • (D A T s r • K0 A T s r + K2 A T s r * K2 A T s r)) (0 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, zero_add] <;>
    simp [K0, K1, K2, D, N, denom] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem mixed12_row1 (A T s r : K) :
    (denom A T s r 4 • (K1 A T s r * K2 A T s r)) (1 : Fin 8) = (N A T s r • (D A T s r • K0 A T s r + K2 A T s r * K2 A T s r)) (1 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, zero_add] <;>
    simp [K0, K1, K2, D, N, denom] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem mixed12_row2 (A T s r : K) :
    (denom A T s r 4 • (K1 A T s r * K2 A T s r)) (2 : Fin 8) = (N A T s r • (D A T s r • K0 A T s r + K2 A T s r * K2 A T s r)) (2 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, zero_add] <;>
    simp [K0, K1, K2, D, N, denom] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem mixed12_row3 (A T s r : K) :
    (denom A T s r 4 • (K1 A T s r * K2 A T s r)) (3 : Fin 8) = (N A T s r • (D A T s r • K0 A T s r + K2 A T s r * K2 A T s r)) (3 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, zero_add] <;>
    simp [K0, K1, K2, D, N, denom] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem mixed12_row4 (A T s r : K) :
    (denom A T s r 4 • (K1 A T s r * K2 A T s r)) (4 : Fin 8) = (N A T s r • (D A T s r • K0 A T s r + K2 A T s r * K2 A T s r)) (4 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, zero_add] <;>
    simp [K0, K1, K2, D, N, denom] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem mixed12_row5 (A T s r : K) :
    (denom A T s r 4 • (K1 A T s r * K2 A T s r)) (5 : Fin 8) = (N A T s r • (D A T s r • K0 A T s r + K2 A T s r * K2 A T s r)) (5 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, zero_add] <;>
    simp [K0, K1, K2, D, N, denom] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem mixed12_row6 (A T s r : K) :
    (denom A T s r 4 • (K1 A T s r * K2 A T s r)) (6 : Fin 8) = (N A T s r • (D A T s r • K0 A T s r + K2 A T s r * K2 A T s r)) (6 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, zero_add] <;>
    simp [K0, K1, K2, D, N, denom] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem mixed12_row7 (A T s r : K) :
    (denom A T s r 4 • (K1 A T s r * K2 A T s r)) (7 : Fin 8) = (N A T s r • (D A T s r • K0 A T s r + K2 A T s r * K2 A T s r)) (7 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, zero_add] <;>
    simp [K0, K1, K2, D, N, denom] <;> ring

private theorem mixed12 (A T s r : K) :
    denom A T s r 4 • (K1 A T s r * K2 A T s r) =
      N A T s r • (D A T s r • K0 A T s r + K2 A T s r * K2 A T s r) := by
  apply fin8_ext
  · exact mixed12_row0 A T s r
  · exact mixed12_row1 A T s r
  · exact mixed12_row2 A T s r
  · exact mixed12_row3 A T s r
  · exact mixed12_row4 A T s r
  · exact mixed12_row5 A T s r
  · exact mixed12_row6 A T s r
  · exact mixed12_row7 A T s r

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

private theorem relation_matrix (A T s r : K) :
    relation A T s r 4 =
      !![0, denom A T s r 4, 0;
        N A T s r, 2 * denom A T s r 4, 0;
        N A T s r, denom A T s r 4, denom A T s r 4] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [relation, denom, N] <;> ring

theorem words_polynomial (A T s r : K) (j : Fin 3) :
    denom A T s r 4 • polynomialExtra (numerator A T s r) j =
      ∑ i : Fin 3, relation A T s r 4 i j •
        polynomialBase (D A T s r) (numerator A T s r) i := by
  rw [relation_matrix]
  exact special_words (D A T s r) (denom A T s r 4) (N A T s r)
    (numerator A T s r) (square0 A T s r) (square1 A T s r) (mixed12 A T s r) j

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem trace_polynomial (A T s r : K) :
    (numerator A T s r 0 * grading).trace = 0 := by
  simp only [grading, Matrix.trace, Matrix.mul_diagonal, Fin.sum_univ_succ,
    Fin.sum_univ_zero, add_zero, zero_add]
  simp [numerator, K0]
  ring

end Brent.Paper2.Spectral.CanonicalTargets.Compact4
