import Brent.Paper2.Spectral.TransferJacobian

/-! Sparse coordinates of the actual spectral derivative. Multiplication
by an elementary matrix selects one row or column; the second equation
therefore needs only four products of the retained coefficient matrices. -/
namespace Brent.Paper2.Spectral.TransferJacobian
open Brent.Paper2.Residual
open scoped BigOperators
set_option Elab.async false

variable {R : Type*} [CommRing R]

theorem elementary_mul_entry (A : M R) (e : Nat) (k : Fin 32) (i j : I) :
    (elementary (R := R) e k * A) i j = if i = row k then A (col e k) j else 0 := by
  classical
  by_cases hi : i = row k
  · simp [Matrix.mul_apply, elementary, hi]
  · simp [Matrix.mul_apply, elementary, hi]

theorem mul_elementary_entry (A : M R) (e : Nat) (k : Fin 32) (i j : I) :
    (A * elementary (R := R) e k) i j = if j = col e k then A i (row k) else 0 := by
  classical
  by_cases hj : j = col e k
  · simp [Matrix.mul_apply, elementary, hj]
  · simp [Matrix.mul_apply, elementary, hj]

theorem first_left_elementary (X Z : M R) (e : Nat) (k : Fin 32) :
    dfirst X Z (elementary (R := R) e k) 0 = elementary (R := R) e k * Z - Z * elementary (R := R) e k := by
  simp [dfirst, bracket]

theorem first_right_elementary (X Z : M R) (e : Nat) (k : Fin 32) :
    dfirst X Z 0 (elementary (R := R) e k) = X * elementary (R := R) e k - elementary (R := R) e k * X := by
  simp [dfirst, bracket]

theorem second_left_elementary (a b c X Z : M R) (e : Nat) (k : Fin 32) :
    dsecond a b c X Z (elementary (R := R) e k) 0 =
      elementary (R := R) e k * (c - b * Z) + (Z * b - c) * elementary (R := R) e k := by
  simp only [dsecond, bracket, Matrix.zero_mul, Matrix.mul_zero,
    sub_zero, sub_self, add_zero, zero_add, Matrix.mul_sub, Matrix.sub_mul,
    ← Matrix.mul_assoc]
  abel

theorem second_right_elementary (a b c X Z : M R) (e : Nat) (k : Fin 32) :
    dsecond a b c X Z 0 (elementary (R := R) e k) =
      (a - X * b) * elementary (R := R) e k + elementary (R := R) e k * (b * X - a) := by
  simp only [dsecond, bracket, Matrix.zero_mul, Matrix.mul_zero,
    sub_zero, sub_self, add_zero, zero_add, Matrix.mul_sub, Matrix.sub_mul,
    ← Matrix.mul_assoc]
  abel

def sparseJac (X Z cZ Zc aX Xa : M R) : Matrix (Fin 64) (Fin 64) R :=
  fun i j =>
    let k := Fin.ofNat 32 j.val
    let r := Fin.ofNat 32 i.val
    if i.val < 32 then
      if j.val < 32 then
        (if row r = row k then Z (col 1 k) (col 1 r) else 0) -
          (if col 1 r = col 1 k then Z (row r) (row k) else 0)
      else
        (if col 1 r = col 0 k then X (row r) (row k) else 0) -
          (if row r = row k then X (col 0 k) (col 1 r) else 0)
    else
      if j.val < 32 then
        (if row r = row k then cZ (col 1 k) (col 0 r) else 0) +
          (if col 0 r = col 1 k then Zc (row r) (row k) else 0)
      else
        (if col 0 r = col 0 k then aX (row r) (row k) else 0) +
          (if row r = row k then Xa (col 0 k) (col 0 r) else 0)

theorem jac_eq_sparse (a b c X Z : M R) :
    jac a b c X Z = sparseJac X Z (c - b * Z) (Z * b - c)
      (a - X * b) (b * X - a) := by
  ext i j
  by_cases hi : i.val < 32 <;> by_cases hj : j.val < 32
  all_goals
    simp only [jac, sparseJac, hi, hj, if_true, if_false,
      first_left_elementary, first_right_elementary,
      second_left_elementary, second_right_elementary,
      Matrix.add_apply, Matrix.sub_apply, elementary_mul_entry, mul_elementary_entry]

end Brent.Paper2.Spectral.TransferJacobian
