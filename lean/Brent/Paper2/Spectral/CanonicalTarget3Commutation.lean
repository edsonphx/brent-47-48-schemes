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

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem commute01_row0 (A T s r : K) :
    (K0 A T s r * K1 A T s r) (0 : Fin 8) = (K1 A T s r * K0 A T s r) (0 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [K0,K1,D] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem commute01_row1 (A T s r : K) :
    (K0 A T s r * K1 A T s r) (1 : Fin 8) = (K1 A T s r * K0 A T s r) (1 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [K0,K1,D] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem commute01_row2 (A T s r : K) :
    (K0 A T s r * K1 A T s r) (2 : Fin 8) = (K1 A T s r * K0 A T s r) (2 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [K0,K1,D] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem commute01_row3 (A T s r : K) :
    (K0 A T s r * K1 A T s r) (3 : Fin 8) = (K1 A T s r * K0 A T s r) (3 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [K0,K1,D] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem commute01_row4 (A T s r : K) :
    (K0 A T s r * K1 A T s r) (4 : Fin 8) = (K1 A T s r * K0 A T s r) (4 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [K0,K1,D] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem commute01_row5 (A T s r : K) :
    (K0 A T s r * K1 A T s r) (5 : Fin 8) = (K1 A T s r * K0 A T s r) (5 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [K0,K1,D] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem commute01_row6 (A T s r : K) :
    (K0 A T s r * K1 A T s r) (6 : Fin 8) = (K1 A T s r * K0 A T s r) (6 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [K0,K1,D] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem commute01_row7 (A T s r : K) :
    (K0 A T s r * K1 A T s r) (7 : Fin 8) = (K1 A T s r * K0 A T s r) (7 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [K0,K1,D] <;> ring

theorem commute01 (A T s r : K) : Commute (K0 A T s r) (K1 A T s r) := by
  change K0 A T s r * K1 A T s r = K1 A T s r * K0 A T s r
  exact fin8_ext
    (commute01_row0 A T s r)     (commute01_row1 A T s r)
    (commute01_row2 A T s r)     (commute01_row3 A T s r)
    (commute01_row4 A T s r)     (commute01_row5 A T s r)
    (commute01_row6 A T s r)     (commute01_row7 A T s r)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem commute02_row0 (A T s r : K) :
    (K0 A T s r * K2 A T s r) (0 : Fin 8) = (K2 A T s r * K0 A T s r) (0 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [K0,K2,D] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem commute02_row1 (A T s r : K) :
    (K0 A T s r * K2 A T s r) (1 : Fin 8) = (K2 A T s r * K0 A T s r) (1 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [K0,K2,D] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem commute02_row2 (A T s r : K) :
    (K0 A T s r * K2 A T s r) (2 : Fin 8) = (K2 A T s r * K0 A T s r) (2 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [K0,K2,D] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem commute02_row3 (A T s r : K) :
    (K0 A T s r * K2 A T s r) (3 : Fin 8) = (K2 A T s r * K0 A T s r) (3 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [K0,K2,D] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem commute02_row4 (A T s r : K) :
    (K0 A T s r * K2 A T s r) (4 : Fin 8) = (K2 A T s r * K0 A T s r) (4 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [K0,K2,D] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem commute02_row5 (A T s r : K) :
    (K0 A T s r * K2 A T s r) (5 : Fin 8) = (K2 A T s r * K0 A T s r) (5 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [K0,K2,D] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem commute02_row6 (A T s r : K) :
    (K0 A T s r * K2 A T s r) (6 : Fin 8) = (K2 A T s r * K0 A T s r) (6 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [K0,K2,D] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem commute02_row7 (A T s r : K) :
    (K0 A T s r * K2 A T s r) (7 : Fin 8) = (K2 A T s r * K0 A T s r) (7 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [K0,K2,D] <;> ring

theorem commute02 (A T s r : K) : Commute (K0 A T s r) (K2 A T s r) := by
  change K0 A T s r * K2 A T s r = K2 A T s r * K0 A T s r
  exact fin8_ext
    (commute02_row0 A T s r)     (commute02_row1 A T s r)
    (commute02_row2 A T s r)     (commute02_row3 A T s r)
    (commute02_row4 A T s r)     (commute02_row5 A T s r)
    (commute02_row6 A T s r)     (commute02_row7 A T s r)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem commute12_row0 (A T s r : K) :
    (K1 A T s r * K2 A T s r) (0 : Fin 8) = (K2 A T s r * K1 A T s r) (0 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [K1,K2,D] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem commute12_row1 (A T s r : K) :
    (K1 A T s r * K2 A T s r) (1 : Fin 8) = (K2 A T s r * K1 A T s r) (1 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [K1,K2,D] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem commute12_row2 (A T s r : K) :
    (K1 A T s r * K2 A T s r) (2 : Fin 8) = (K2 A T s r * K1 A T s r) (2 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [K1,K2,D] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem commute12_row3 (A T s r : K) :
    (K1 A T s r * K2 A T s r) (3 : Fin 8) = (K2 A T s r * K1 A T s r) (3 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [K1,K2,D] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem commute12_row4 (A T s r : K) :
    (K1 A T s r * K2 A T s r) (4 : Fin 8) = (K2 A T s r * K1 A T s r) (4 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [K1,K2,D] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem commute12_row5 (A T s r : K) :
    (K1 A T s r * K2 A T s r) (5 : Fin 8) = (K2 A T s r * K1 A T s r) (5 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [K1,K2,D] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem commute12_row6 (A T s r : K) :
    (K1 A T s r * K2 A T s r) (6 : Fin 8) = (K2 A T s r * K1 A T s r) (6 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [K1,K2,D] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem commute12_row7 (A T s r : K) :
    (K1 A T s r * K2 A T s r) (7 : Fin 8) = (K2 A T s r * K1 A T s r) (7 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [K1,K2,D] <;> ring

theorem commute12 (A T s r : K) : Commute (K1 A T s r) (K2 A T s r) := by
  change K1 A T s r * K2 A T s r = K2 A T s r * K1 A T s r
  exact fin8_ext
    (commute12_row0 A T s r)     (commute12_row1 A T s r)
    (commute12_row2 A T s r)     (commute12_row3 A T s r)
    (commute12_row4 A T s r)     (commute12_row5 A T s r)
    (commute12_row6 A T s r)     (commute12_row7 A T s r)

theorem numerator_commute (A T s r : K) (i j : Fin 3) :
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

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem numerator_trace (A T s r : K) :
    (numerator A T s r 0 * grading).trace = 0 := by
  simp only [Matrix.trace,grading,Matrix.mul_diagonal,Fin.sum_univ_succ,
    Fin.sum_univ_zero,add_zero]
  simp [numerator,K0,D] <;> ring


end Brent.Paper2.Spectral.CanonicalTargets.Compact3
