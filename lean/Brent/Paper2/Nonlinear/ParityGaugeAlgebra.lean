import Brent.Paper2.Nonlinear.PhysicalParityInvolution
import Mathlib.Tactic.NoncommRing

/-! Exact algebra of the constant gauges used by the physical source
parity change. Both gauges are involutions, and inverse transport
uses only the original inverse equations. -/
namespace Brent.Paper2.Nonlinear.PhysicalSource
variable {F : Type*} [Field F] [CharZero F]

def parityLeftGauge : M8 (K := F) :=
  Matrix.diagonal (fun i : Fin 8 => parityLeftSign (Fin.ofNat 4 i.val))

def parityRightGauge : M8 (K := F) := fun i j =>
  if i = parityColumnSwap j then parityRightSign (Fin.ofNat 4 j.val) else 0

theorem parityColumnSwap_twice (j : Fin 8) :
    parityColumnSwap (parityColumnSwap j) = j := by
  fin_cases j <;> decide

theorem parityRightSign_swap (j : Fin 8) :
    (parityRightSign (Fin.ofNat 4 (parityColumnSwap j).val) : F) =
      parityRightSign (Fin.ofNat 4 j.val) := by
  fin_cases j <;> norm_num [parityColumnSwap, parityRightSign, Fin.ofNat]

theorem parityLeftSign_self (j : Fin 4) :
    (parityLeftSign j : F) * parityLeftSign j = 1 := by
  fin_cases j <;> norm_num [parityLeftSign]

theorem parityRightSign_self (j : Fin 4) :
    (parityRightSign j : F) * parityRightSign j = 1 := by
  fin_cases j <;> norm_num [parityRightSign]

theorem mul_parityRightGauge (A : M8 (K := F)) (i j : Fin 8) :
    (A * parityRightGauge : M8 (K := F)) i j =
      A i (parityColumnSwap j) * parityRightSign (Fin.ofNat 4 j.val) := by
  classical
  simp [Matrix.mul_apply, parityRightGauge, mul_ite]

theorem parityLeftGauge_self :
    (parityLeftGauge : M8 (K := F)) * parityLeftGauge = 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [parityLeftGauge, Matrix.diagonal_mul, Matrix.diagonal_apply,
      parityLeftSign_self]
  · simp [parityLeftGauge, Matrix.diagonal_mul, Matrix.diagonal_apply,
      Matrix.one_apply, h]

theorem parityRightGauge_self :
    (parityRightGauge : M8 (K := F)) * parityRightGauge = 1 := by
  ext i j
  rw [mul_parityRightGauge]
  by_cases h : i = j
  · subst j
    fin_cases i <;>
      norm_num [parityRightGauge, parityColumnSwap, parityRightSign, Fin.ofNat]
  · simp [parityRightGauge, parityColumnSwap_twice, Matrix.one_apply, h]

theorem parity_matrix_reverse (A B : M8 (K := F))
    (h : A = parityLeftGauge * B * parityRightGauge) :
    B = parityLeftGauge * A * parityRightGauge := by
  symm
  calc
    _ = (parityLeftGauge * parityLeftGauge) * B *
        (parityRightGauge * parityRightGauge) := by rw [h]; noncomm_ring
    _ = B := by rw [parityLeftGauge_self, parityRightGauge_self]; simp

/-- An original right inverse transports across the two involutive
gauges.  No determinant of the transformed source is assumed. -/
theorem parity_inverse_right (A B iA : M8 (K := F))
    (h : A = parityLeftGauge * B * parityRightGauge) (hi : A * iA = 1) :
    B * (parityRightGauge * iA * parityLeftGauge) = 1 := by
  have hr := parity_matrix_reverse A B h
  calc
    _ = parityLeftGauge * A * (parityRightGauge * parityRightGauge) *
        iA * parityLeftGauge := by rw [hr]; noncomm_ring
    _ = 1 := by
      rw [parityRightGauge_self, mul_one, mul_assoc parityLeftGauge A iA,
        hi, mul_one, parityLeftGauge_self]

theorem parity_inverse_left (A B iA : M8 (K := F))
    (h : A = parityLeftGauge * B * parityRightGauge) (hi : iA * A = 1) :
    (parityRightGauge * iA * parityLeftGauge) * B = 1 := by
  have hr := parity_matrix_reverse A B h
  calc
    _ = parityRightGauge * iA * (parityLeftGauge * parityLeftGauge) *
        A * parityRightGauge := by rw [hr]; noncomm_ring
    _ = 1 := by
      rw [parityLeftGauge_self, mul_one, mul_assoc parityRightGauge iA A,
        hi, mul_one, parityRightGauge_self]

/-- A paired ratio changes only by the left involution; the right
gauge, including its parity exchange, cancels exactly. -/
theorem parity_ratio (A iA : M8 (K := F)) :
    (parityLeftGauge * A * parityRightGauge) *
        (parityRightGauge * iA * parityLeftGauge) =
      parityLeftGauge * (A * iA) * parityLeftGauge := by
  calc
    _ = parityLeftGauge * A * (parityRightGauge * parityRightGauge) *
        iA * parityLeftGauge := by noncomm_ring
    _ = _ := by rw [parityRightGauge_self, mul_one]; noncomm_ring

theorem parity_conjugate_mul (A B : M8 (K := F)) :
    (parityLeftGauge * A * parityLeftGauge) *
        (parityLeftGauge * B * parityLeftGauge) =
      parityLeftGauge * (A * B) * parityLeftGauge := by
  calc
    _ = parityLeftGauge * A * (parityLeftGauge * parityLeftGauge) *
        B * parityLeftGauge := by noncomm_ring
    _ = _ := by rw [parityLeftGauge_self, mul_one]; noncomm_ring

theorem parity_conjugate_linear (A : M8 (K := F)) (a c : F) :
    a • (1 : M8 (K := F)) + c • (parityLeftGauge * A * parityLeftGauge) =
      parityLeftGauge * (a • (1 : M8 (K := F)) + c • A) * parityLeftGauge := by
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, parityLeftGauge_self]

theorem parity_conjugate_quadratic (A : M8 (K := F)) (a c : F) :
    (parityLeftGauge * A * parityLeftGauge)^2 -
        c • (parityLeftGauge * A * parityLeftGauge) - a • (1 : M8 (K := F)) =
      parityLeftGauge * (A^2 - c • A - a • (1 : M8 (K := F))) * parityLeftGauge := by
  rw [pow_two, parity_conjugate_mul, ← pow_two]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, parityLeftGauge_self]

theorem parity_conjugate_inverse_right (A iA : M8 (K := F)) (hi : A * iA = 1) :
    (parityLeftGauge * A * parityLeftGauge) *
        (parityLeftGauge * iA * parityLeftGauge) = 1 := by
  rw [parity_conjugate_mul, hi, mul_one, parityLeftGauge_self]

end Brent.Paper2.Nonlinear.PhysicalSource
