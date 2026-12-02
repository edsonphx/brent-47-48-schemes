import Brent.Paper2.Nonlinear.AlternatingEvenPairingFactors
import Brent.Paper2.Nonlinear.AlternatingPairingEntry
import Brent.Paper2.Nonlinear.EvenPairingGraphCoefficients
import Mathlib.Tactic.LinearCombination

/-! Assembly of the original even source pairing from sparse source
factors and independent graph coefficients. No six-variable rational
expression is expanded before the source denominator is cancelled. -/
namespace Brent.Paper2.Nonlinear.PhysicalSource
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def evenPairingDefect (b : Base K) (i j : Fin 4) : K :=
  evenGram b i j+omegaH0 b j i*Eprime b 0 j-E b 0 i*omegaH0 b i j+
    E b 0 i*omega b i j*Eprime b 0 j+
    b.A*(omegaH1 b j i*Eprime b 1 j-E b 1 i*omegaH1 b i j+
      E b 1 i*omega b i j*Eprime b 1 j)

def evenPairingClear (b : Base K) : K := 32*b.A*b.T*(b.A+1)*k b

def evenPairingCombination (b : Base K) : M4 (K:=K) :=
  let q := evenPairingGraphCoefficient b
  !![0,
      (-4*b.A*(b.A + 1)*(b.A + b.T^2))*b.s*b.r*q 0,
      (2*b.A*b.T^2*(b.A + b.T^2))*b.s*b.r*q 1+(2*b.A*(b.A + b.T^2))*b.s*q 2,
      (-2*b.A*(b.A + 1))*b.s*b.r*q 3+(2*b.A*b.T*(b.A + 1))*b.r*q 4;
     (-4*b.A*(b.A + 1)*(b.A + b.T^2))*b.s*b.r*q 5,
      0,
      (2*b.A*b.T^2*(b.A + b.T^2))*b.s*b.r*q 6+(-2*b.A*(b.A + b.T^2))*b.r*q 7,
      (2*b.A*(b.A + 1))*b.r^2*q 8+(2*b.A*b.T*(b.A + 1))*b.r*q 9;
     (-2*b.A*b.T^2*(b.A + b.T^2))*b.s*b.r*q 10+(-2*b.A*(b.A + b.T^2))*b.s*q 11,
      (-2*b.A*b.T^2*(b.A + b.T^2))*b.s*b.r*q 12+(2*b.A*(b.A + b.T^2))*b.r*q 13,
      0,
      (-b.A*(b.A + 1)*(b.A + b.T^2))*b.r*q 14;
     (2*b.A*(b.A + 1))*b.s*b.r*q 15+(-2*b.A*b.T*(b.A + 1))*b.r*q 16,
      (-2*b.A*(b.A + 1))*b.r^2*q 17+(-2*b.A*b.T*(b.A + 1))*b.r*q 18,
      (b.A*(b.A + 1)*(b.A + b.T^2))*b.r*q 19,
      0]

private theorem evenPairingDefect_cleared (b : Base K) (u : UnitOpen b)
    (i j : Fin 4) :
    evenPairingClear b*evenPairingDefect b i j=evenPairingCombination b i j := by
  -- The source coefficient identity holds for four independent graph rows.
  -- Keep those rows abstract while clearing the source denominators.
  unfold evenPairingDefect evenPairingCombination evenPairingGraphCoefficient
  generalize E b 0 = X
  generalize Eprime b 0 = Y
  generalize E b 1 = U
  generalize Eprime b 1 = V
  have hA := u.A
  have hT := u.T
  have hA1 := u.A1
  have hk := u.k
  fin_cases i <;> fin_cases j <;>
    dsimp [evenPairingClear,evenPairingCoefficient,
      evenGram,omegaH0,omegaH1,omega,k] <;>
    field_simp [hA,hT,hA1,hk] <;> ring <;> simp -failIfUnchanged only [or_true]

private theorem evenPairingCombination_zero (b : Base K) (u : UnitOpen b)
    (i j : Fin 4) : evenPairingCombination b i j=0 := by
  fin_cases i <;> fin_cases j <;>
    simp [evenPairingCombination,evenPairingGraphCoefficient_zero b u]

theorem evenPairingDefect_zero (b : Base K) (u : UnitOpen b) (i j : Fin 4) :
    evenPairingDefect b i j=0 := by
  have hc : evenPairingClear b≠0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (by norm_num : (32 : K)≠0) u.A) u.T) u.A1) u.k
  apply mul_left_cancel₀ hc
  rw [mul_zero,evenPairingDefect_cleared b u,evenPairingCombination_zero b u]

theorem evenPairing_weighted_zero (b : Base K) (u : UnitOpen b) (i j : Fin 4) :
    ((H b 0-diag (E b 0)).transpose*omega b*(H b 0-diag (Eprime b 0))) i j+
      b.A*((H b 1-diag (E b 1)).transpose*omega b*(H b 1-diag (Eprime b 1))) i j=0 := by
  have h0 := shifted_alternating_entry b (H b 0) (H b 0) (E b 0) (Eprime b 0) i j
  have h1 := shifted_alternating_entry b (H b 1) (H b 1) (E b 1) (Eprime b 1) i j
  rw [omega_H0_sparse b u] at h0
  rw [omega_H1_sparse b u] at h1
  have hg := congrArg (fun M => M i j) (even_gram_sparse b u)
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at hg
  have hz := evenPairingDefect_zero b u i j
  unfold evenPairingDefect at hz
  linear_combination h0+b.A*h1+hg+hz

/-- The original first source pairing, with all sixteen entries
proved by exact sparse certificates over the full source field. -/
theorem pairing0_from_sparse (b : Base K) (u : UnitOpen b) : lhs b 0=rhs b 0 := by
  ext i j
  have hz := evenPairing_weighted_zero b u i j
  have he := eq_neg_of_add_eq_zero_left hz
  change ((H b 0-diag (E b 0)).transpose*omega b*
    ((-b.A⁻¹) • (H b 0-diag (Eprime b 0)))) i j=
      ((H b 1-diag (E b 1)).transpose*omega b*
        ((1 : K) • (H b 1-diag (Eprime b 1)))) i j
  rw [Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_apply,Matrix.smul_apply]
  simp only [smul_eq_mul,one_mul]
  rw [he,neg_mul_neg,← mul_assoc,inv_mul_cancel₀ u.A,one_mul]

end Brent.Paper2.Nonlinear.PhysicalSource
