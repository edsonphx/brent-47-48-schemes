import Brent.Paper2.Spectral.CanonicalTarget2CompactData
import Brent.Paper2.Spectral.CanonicalTargetPolynomialTransport

/-! Polynomial commutation, quadratic-word, and trace certificates for target 2.
These certificates are independent of the normalized product certificates.
-/

namespace Brent.Paper2.Spectral.CanonicalTargets.CompactTwo
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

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



theorem pair01 (A T s r : K) :
    Commute (K0 A T s r) (K1 A T s r) := by
  change K0 A T s r*K1 A T s r = K1 A T s r*K0 A T s r
  apply fin8_ext
  all_goals apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] <;>
    simp [K0,K1] <;> (generalize hk : A+T^2 = k; ring)

theorem pair02 (A T s r : K) :
    Commute (K0 A T s r) (K2 A T s r) := by
  change K0 A T s r*K2 A T s r = K2 A T s r*K0 A T s r
  apply fin8_ext
  all_goals apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] <;>
    simp [K0,K2] <;> (generalize hk : A+T^2 = k; ring)

theorem pair12 (A T s r : K) :
    Commute (K1 A T s r) (K2 A T s r) := by
  change K1 A T s r*K2 A T s r = K2 A T s r*K1 A T s r
  apply fin8_ext
  all_goals apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] <;>
    simp [K1,K2] <;> (generalize hk : A+T^2 = k; ring)

theorem word0 (A T s r : K) :
    denom A T s r 2 • polynomialExtra (numerator A T s r) 0 =
      ∑ i : Fin 3,relation A T s r 2 i 0 •
        polynomialBase (D A T s r) (numerator A T s r) i := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change denom A T s r 2 • (K1 A T s r*K2 A T s r) =
    relation A T s r 2 0 0 • ((D A T s r)^2 • (1 : M (K := K))) +
      (relation A T s r 2 1 0 • (D A T s r • K0 A T s r) +
        relation A T s r 2 2 0 • (K2 A T s r*K2 A T s r))
  apply fin8_ext
  all_goals apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,
      Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] <;>
    simp [K0,K1,K2,D,denom,relation,Matrix.one_apply,Fin.ofNat] <;>
    (generalize hk : A+T^2 = k; ring)

theorem word1 (A T s r : K) :
    denom A T s r 2 • polynomialExtra (numerator A T s r) 1 =
      ∑ i : Fin 3,relation A T s r 2 i 1 •
        polynomialBase (D A T s r) (numerator A T s r) i := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change denom A T s r 2 • (K1 A T s r*K1 A T s r) =
    relation A T s r 2 0 1 • ((D A T s r)^2 • (1 : M (K := K))) +
      (relation A T s r 2 1 1 • (D A T s r • K0 A T s r) +
        relation A T s r 2 2 1 • (K2 A T s r*K2 A T s r))
  apply fin8_ext
  all_goals apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,
      Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] <;>
    simp [K0,K1,K2,D,denom,relation,Matrix.one_apply,Fin.ofNat] <;>
    (generalize hk : A+T^2 = k; ring) <;> simp only [true_or]

theorem word2 (A T s r : K) :
    denom A T s r 2 • polynomialExtra (numerator A T s r) 2 =
      ∑ i : Fin 3,relation A T s r 2 i 2 •
        polynomialBase (D A T s r) (numerator A T s r) i := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change denom A T s r 2 • (K0 A T s r*K0 A T s r) =
    relation A T s r 2 0 2 • ((D A T s r)^2 • (1 : M (K := K))) +
      (relation A T s r 2 1 2 • (D A T s r • K0 A T s r) +
        relation A T s r 2 2 2 • (K2 A T s r*K2 A T s r))
  apply fin8_ext
  all_goals apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,
      Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] <;>
    simp [K0,K1,K2,D,denom,relation,Matrix.one_apply,Fin.ofNat] <;>
    (generalize hk : A+T^2 = k; ring)

theorem polynomial_trace (A T s r : K) :
    (numerator A T s r 0*grading).trace = 0 := by
  simp [numerator,K0,Matrix.trace,grading,Matrix.mul_diagonal,
    Fin.sum_univ_succ,Fin.sum_univ_zero] <;> ring

theorem polynomial_commutation (A T s r : K) (i j : Fin 3) :
    Commute (numerator A T s r i) (numerator A T s r j) := by
  fin_cases i <;> fin_cases j
  · exact Commute.refl _
  · exact pair01 A T s r
  · exact pair02 A T s r
  · exact (pair01 A T s r).symm
  · exact Commute.refl _
  · exact pair12 A T s r
  · exact (pair02 A T s r).symm
  · exact (pair12 A T s r).symm
  · exact Commute.refl _

theorem polynomial_words (A T s r : K) (j : Fin 3) :
    denom A T s r 2 • polynomialExtra (numerator A T s r) j =
      ∑ i : Fin 3,relation A T s r 2 i j •
        polynomialBase (D A T s r) (numerator A T s r) i := by
  fin_cases j
  · exact word0 A T s r
  · exact word1 A T s r
  · exact word2 A T s r

end Brent.Paper2.Spectral.CanonicalTargets.CompactTwo
