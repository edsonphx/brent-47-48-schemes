import Brent.Paper2.Spectral.CanonicalTargets

/-! Exact transport from polynomial target certificates.

A common scalar denominator is cleared once for the three generators.
The resulting polynomial commutation, quadratic-word, and trace identities
imply the original normalized target statements without unfolding an inverse.
-/

namespace Brent.Paper2.Spectral.CanonicalTargets
open scoped BigOperators
variable {K : Type*} [Field K]

def polynomialBase (d : K) (n : Fin 3 → M (K := K)) (i : Fin 3) : M (K := K) :=
  ![d^2 • 1,d • n 0,n 2*n 2] i

def polynomialExtra (n : Fin 3 → M (K := K)) (i : Fin 3) : M (K := K) :=
  ![n 1*n 2,n 1*n 1,n 0*n 0] i

theorem polynomialBase_scaled (d : K) (hd : d ≠ 0)
    (n : Fin 3 → M (K := K)) (i : Fin 3) :
    (d⁻¹)^2 • polynomialBase d n i =
      ![1,d⁻¹ • n 0,(d⁻¹ • n 2)*(d⁻¹ • n 2)] i := by
  fin_cases i
  · change (d⁻¹)^2 • (d^2 • (1 : M (K := K))) = 1
    rw [smul_smul,← mul_pow,inv_mul_cancel₀ hd,one_pow,one_smul]
  · change (d⁻¹)^2 • (d • n 0) = d⁻¹ • n 0
    rw [smul_smul,pow_two,mul_assoc,inv_mul_cancel₀ hd,mul_one]
  · change (d⁻¹)^2 • (n 2*n 2) = (d⁻¹ • n 2)*(d⁻¹ • n 2)
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,pow_two]

theorem polynomialExtra_scaled (d : K) (n : Fin 3 → M (K := K)) (i : Fin 3) :
    (d⁻¹)^2 • polynomialExtra n i =
      ![(d⁻¹ • n 1)*(d⁻¹ • n 2),(d⁻¹ • n 1)*(d⁻¹ • n 1),
        (d⁻¹ • n 0)*(d⁻¹ • n 0)] i := by
  fin_cases i
  · change (d⁻¹)^2 • (n 1*n 2) = (d⁻¹ • n 1)*(d⁻¹ • n 2)
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,pow_two]
  · change (d⁻¹)^2 • (n 1*n 1) = (d⁻¹ • n 1)*(d⁻¹ • n 1)
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,pow_two]
  · change (d⁻¹)^2 • (n 0*n 0) = (d⁻¹ • n 0)*(d⁻¹ • n 0)
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,pow_two]

theorem words_of_polynomial (A T s r : K) (g : Fin 5)
    (d : K) (n : Fin 3 → M (K := K)) (hd : d ≠ 0)
    (hn : ∀ h, normalized A T s r g h = d⁻¹ • n h)
    (hp : ∀ j, denom A T s r g • polynomialExtra n j =
      ∑ i : Fin 3,relation A T s r g i j • polynomialBase d n i)
    (j : Fin 3) :
    denom A T s r g • extraWord A T s r g j =
      ∑ i : Fin 3,relation A T s r g i j • baseWord A T s r g i := by
  have hb (i : Fin 3) : (d⁻¹)^2 • polynomialBase d n i = baseWord A T s r g i := by
    simpa only [baseWord,hn] using polynomialBase_scaled d hd n i
  have he : (d⁻¹)^2 • polynomialExtra n j = extraWord A T s r g j := by
    simpa only [extraWord,hn] using polynomialExtra_scaled d n j
  calc
    _ = (d⁻¹)^2 • (denom A T s r g • polynomialExtra n j) := by
      rw [smul_comm,he]
    _ = (d⁻¹)^2 • (∑ i : Fin 3,relation A T s r g i j • polynomialBase d n i) :=
      congrArg (fun x : M (K := K) => (d⁻¹)^2 • x) (hp j)
    _ = _ := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_comm,hb]

theorem commutation_of_polynomial (A T s r : K) (g : Fin 5)
    (d : K) (n : Fin 3 → M (K := K))
    (hn : ∀ h, normalized A T s r g h = d⁻¹ • n h)
    (hp : ∀ i j, Commute (n i) (n j)) (i j : Fin 3) :
    Commute (normalized A T s r g i) (normalized A T s r g j) := by
  change normalized A T s r g i*normalized A T s r g j =
    normalized A T s r g j*normalized A T s r g i
  rw [hn,hn]
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,(hp i j).eq]

theorem trace_of_polynomial (A T s r : K) (g : Fin 5)
    (d : K) (n : Fin 3 → M (K := K))
    (hn : ∀ h, normalized A T s r g h = d⁻¹ • n h)
    (hp : (n 0*grading).trace = 0) :
    (normalized A T s r g 0*grading).trace = 0 := by
  rw [hn,Matrix.smul_mul,Matrix.trace_smul,hp,smul_zero]

end Brent.Paper2.Spectral.CanonicalTargets
