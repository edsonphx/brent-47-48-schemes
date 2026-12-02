import Brent.Paper2.Nonlinear.AlternatingOddPairingFactors
import Brent.Paper2.Nonlinear.AlternatingPairingEntry
import Brent.Paper2.Nonlinear.OddPairingGraphCoefficients
import Mathlib.Tactic.LinearCombination

/-! Both original odd source pairings assembled from their sparse
source products and exact graph coefficient certificates. The left
transpose uses the original reversed source grade throughout. -/
namespace Brent.Paper2.Nonlinear.PhysicalSource
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def oddPairingClear (b : Base K) : K := 32*b.A*b.T*(b.A+1)*k b

def oddPairingDefect2 (b : Base K) (i j : Fin 4) : K :=
  oddGram2 b i j+omegaH2 (flip b) j i*Eprime b 0 j-
    E b 2 i*omegaH0 (flip b) i j+E b 2 i*omega (flip b) i j*Eprime b 0 j+
    b.A*(omegaH1 b j i*Eprime b 3 j-E b 1 i*omegaH3 b i j+
      E b 1 i*omega b i j*Eprime b 3 j)

def oddPairingDefect3 (b : Base K) (i j : Fin 4) : K :=
  oddGram3 b i j+omegaH3 (flip b) j i*Eprime b 0 j-
    E b 3 i*omegaH0 (flip b) i j+E b 3 i*omega (flip b) i j*Eprime b 0 j-
    (omegaH1 b j i*Eprime b 2 j-E b 1 i*omegaH2 b i j+
      E b 1 i*omega b i j*Eprime b 2 j)

def oddPairingCombination2 (b : Base K) : M4 (K:=K) :=
  let q := oddPairingGraphCoefficient2 b
  !![0,
      (-4*b.A*(b.A + 1)*(b.A + b.T^2))*b.s*b.r*q 0,
      (2*b.A*b.T^2*(b.A + b.T^2))*b.s*b.r*q 1+(-2*b.A*(b.A + b.T^2))*b.s*q 2,
      (-2*b.A*(b.A + 1))*b.s*b.r*q 3+(-2*b.A*b.T*(b.A + 1))*b.r*q 4;
     (-4*b.A*(b.A + 1)*(b.A + b.T^2))*b.s*b.r*q 5,
      0,
      (2*b.A*b.T^2*(b.A + b.T^2))*b.s*b.r*q 6+(2*b.A*(b.A + b.T^2))*b.r*q 7,
      (2*b.A*(b.A + 1))*b.r^2*q 8+(-2*b.A*b.T*(b.A + 1))*b.r*q 9;
     (-2*b.A*b.T^2*(b.A + b.T^2))*b.s*b.r*q 10+(2*b.A*(b.A + b.T^2))*b.s*q 11,
      (-2*b.A*b.T^2*(b.A + b.T^2))*b.s*b.r*q 12+(-2*b.A*(b.A + b.T^2))*b.r*q 13,
      0,
      (b.A*(b.A + 1)*(b.A + b.T^2))*b.r*q 14;
     (2*b.A*(b.A + 1))*b.s*b.r*q 15+(2*b.A*b.T*(b.A + 1))*b.r*q 16,
      (-2*b.A*(b.A + 1))*b.r^2*q 17+(2*b.A*b.T*(b.A + 1))*b.r*q 18,
      (-b.A*(b.A + 1)*(b.A + b.T^2))*b.r*q 19,
      0]

private theorem oddPairingDefect2_cleared (b : Base K) (u : UnitOpen b)
    (i j : Fin 4) :
    oddPairingClear b*oddPairingDefect2 b i j=oddPairingCombination2 b i j := by
  have hA := u.A
  have hT := u.T
  have hA1 := u.A1
  have hk := u.k
  fin_cases i <;> fin_cases j <;>
    simp [oddPairingClear,oddPairingDefect2,oddPairingCombination2,
      oddPairingGraphCoefficient2,oddPairingCoefficient2,
      oddGram2,omegaH0,omegaH1,omegaH2,omegaH3,omega,flip,k] <;>
    field_simp [hA,hT,hA1,hk] <;> ring <;> simp -failIfUnchanged only [or_true]

private theorem oddPairingCombination2_zero (b : Base K) (u : UnitOpen b)
    (i j : Fin 4) : oddPairingCombination2 b i j=0 := by
  fin_cases i <;> fin_cases j <;>
    simp [oddPairingCombination2,oddPairingGraphCoefficient2_zero b u]

theorem oddPairingDefect2_zero (b : Base K) (u : UnitOpen b) (i j : Fin 4) :
    oddPairingDefect2 b i j=0 := by
  have hc : oddPairingClear b≠0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (by norm_num : (32 : K)≠0) u.A) u.T) u.A1) u.k
  apply mul_left_cancel₀ hc
  rw [mul_zero,oddPairingDefect2_cleared b u,oddPairingCombination2_zero b u]

def oddPairingCombination3 (b : Base K) : M4 (K:=K) :=
  let q := oddPairingGraphCoefficient3 b
  !![0,
      (-16*b.A*b.T*(b.A + 1)*(b.A + b.T^2))*b.s*b.r*q 0,
      (4*b.A*b.T^2*(b.A + b.T^2))*b.s*b.r*q 1+(-4*b.A*b.T*(b.A + b.T^2))*b.s*q 2,
      (-8*b.A*b.T*(b.A + 1))*b.s*b.r*q 3+(-8*b.A*b.T*(b.A + 1))*b.r*q 4;
     (-16*b.T*(b.A + 1)*(b.A + b.T^2))*b.s*b.r*q 5,
      0,
      (4*b.T^2*(b.A + b.T^2))*b.s*b.r*q 6+(4*b.A*b.T*(b.A + b.T^2))*b.r*q 7,
      (8*b.A*b.T*(b.A + 1)^2)*b.r^2*q 8+(-8*b.A*b.T*(b.A + 1)^2)*b.r*q 9;
     (-8*b.A*b.T^2*(b.A + b.T^2))*b.s*b.r*q 10+(8*b.A*b.T*(b.A + b.T^2))*b.s*q 11,
      (-8*b.A*b.T^2*(b.A + 1)*(b.A + b.T^2))*b.s*b.r*q 12+(-8*b.A*b.T*(b.A + 1)*(b.A + b.T^2))*b.r*q 13,
      0,
      0;
     (4*b.A*(b.A + 1))*b.s*b.r*q 14+(4*b.T*(b.A + 1))*b.r*q 15,
      (-4*b.A*(b.A + 1))*b.r^2*q 16+(4*b.A*b.T*(b.A + 1))*b.r*q 17,
      ((-4*b.A - 4)*(b.A + b.T^2))*b.r*q 18,
      0]

private theorem oddPairingDefect3_cleared (b : Base K) (u : UnitOpen b)
    (i j : Fin 4) :
    oddPairingClear b*oddPairingDefect3 b i j=oddPairingCombination3 b i j := by
  have hA := u.A
  have hT := u.T
  have hA1 := u.A1
  have hk := u.k
  fin_cases i <;> fin_cases j <;>
    simp [oddPairingClear,oddPairingDefect3,oddPairingCombination3,
      oddPairingGraphCoefficient3,oddPairingCoefficient3,
      oddGram3,omegaH0,omegaH1,omegaH2,omegaH3,omega,flip,k] <;>
    field_simp [hA,hT,hA1,hk] <;> ring <;> simp -failIfUnchanged only [or_true]

private theorem oddPairingCombination3_zero (b : Base K) (u : UnitOpen b)
    (i j : Fin 4) : oddPairingCombination3 b i j=0 := by
  fin_cases i <;> fin_cases j <;>
    simp [oddPairingCombination3,oddPairingGraphCoefficient3_zero b u]

theorem oddPairingDefect3_zero (b : Base K) (u : UnitOpen b) (i j : Fin 4) :
    oddPairingDefect3 b i j=0 := by
  have hc : oddPairingClear b≠0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (by norm_num : (32 : K)≠0) u.A) u.T) u.A1) u.k
  apply mul_left_cancel₀ hc
  rw [mul_zero,oddPairingDefect3_cleared b u,oddPairingCombination3_zero b u]

theorem oddPairing2_weighted_zero (b : Base K) (u : UnitOpen b) (i j : Fin 4) :
    ((H (flip b) 2-diag (E b 2)).transpose*omega (flip b)*
        (H (flip b) 0-diag (Eprime b 0))) i j+
      b.A*((H b 1-diag (E b 1)).transpose*omega b*(H b 3-diag (Eprime b 3))) i j=0 := by
  have h0 := shifted_alternating_entry (flip b) (H (flip b) 2) (H (flip b) 0)
    (E b 2) (Eprime b 0) i j
  have h1 := shifted_alternating_entry b (H b 1) (H b 3) (E b 1) (Eprime b 3) i j
  rw [omega_H2_sparse (flip b) u.flip,omega_H0_sparse (flip b) u.flip] at h0
  rw [omega_H1_sparse b u,omega_H3_sparse b u] at h1
  have hg := congrArg (fun M => M i j) (odd_gram2_sparse b u)
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at hg
  have hz := oddPairingDefect2_zero b u i j
  unfold oddPairingDefect2 at hz
  linear_combination h0+b.A*h1+hg+hz

theorem oddPairing3_weighted_zero (b : Base K) (u : UnitOpen b) (i j : Fin 4) :
    ((H (flip b) 3-diag (E b 3)).transpose*omega (flip b)*
        (H (flip b) 0-diag (Eprime b 0))) i j-
      ((H b 1-diag (E b 1)).transpose*omega b*(H b 2-diag (Eprime b 2))) i j=0 := by
  have h0 := shifted_alternating_entry (flip b) (H (flip b) 3) (H (flip b) 0)
    (E b 3) (Eprime b 0) i j
  have h1 := shifted_alternating_entry b (H b 1) (H b 2) (E b 1) (Eprime b 2) i j
  rw [omega_H3_sparse (flip b) u.flip,omega_H0_sparse (flip b) u.flip] at h0
  rw [omega_H1_sparse b u,omega_H2_sparse b u] at h1
  have hg := congrArg (fun M => M i j) (odd_gram3_sparse b u)
  simp only [Matrix.sub_apply] at hg
  have hz := oddPairingDefect3_zero b u i j
  unfold oddPairingDefect3 at hz
  linear_combination h0-h1+hg+hz

/-- The full source pairing for the first original odd slice. -/
theorem pairing2_from_sparse (b : Base K) (u : UnitOpen b) : lhs b 2=rhs b 2 := by
  ext i j
  have hz := oddPairing2_weighted_zero b u i j
  have he := eq_neg_of_add_eq_zero_left hz
  change ((H (flip b) 2-diag (E b 2)).transpose*omega (flip b)*
    ((-b.A⁻¹) • (H (flip b) 0-diag (Eprime b 0)))) i j=
      ((H b 1-diag (E b 1)).transpose*omega b*
        ((1 : K) • (H b 3-diag (Eprime b 3)))) i j
  rw [Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_apply,Matrix.smul_apply]
  simp only [smul_eq_mul,one_mul]
  rw [he,neg_mul_neg,← mul_assoc,inv_mul_cancel₀ u.A,one_mul]

/-- The full source pairing for the second original odd slice. -/
theorem pairing3_from_sparse (b : Base K) (u : UnitOpen b) : lhs b 3=rhs b 3 := by
  ext i j
  have he := sub_eq_zero.mp (oddPairing3_weighted_zero b u i j)
  change ((H (flip b) 3-diag (E b 3)).transpose*omega (flip b)*
    ((-b.A⁻¹) • (H (flip b) 0-diag (Eprime b 0)))) i j=
      ((H b 1-diag (E b 1)).transpose*omega b*
        ((-b.A⁻¹) • (H b 2-diag (Eprime b 2)))) i j
  rw [Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_apply,Matrix.smul_apply,he]

end Brent.Paper2.Nonlinear.PhysicalSource
