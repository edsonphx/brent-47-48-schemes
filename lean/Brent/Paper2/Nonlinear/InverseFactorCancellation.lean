import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Inverse-free factor cancellation for the actual first-cross normalization.

The physical application has `Z = L₁ * Q * D`, with certified inverses
for `Z` and `D`.  These identities remove the inverse of the donor matrix
from the normalized expressions.  This module proves only the algebraic
transport; it makes no physical commutation or vanishing assumption.
-/
namespace Brent.Paper2.Nonlinear.InverseFactorCancellation

section Monoid
variable {M : Type*} [Monoid M]

/-- A left inverse of the factored product and a right inverse of its last
factor recover a left inverse of the middle factor. -/
theorem inverse_factor_left (D eZ L Q Z eD : M)
    (hZ : Z = L * Q * D) (heZ : eZ * Z = 1) (heD : D * eD = 1) :
    (D * eZ * L) * Q = 1 := by
  calc
    (D * eZ * L) * Q = ((D * eZ * L) * Q) * (D * eD) := by
      rw [heD, mul_one]
    _ = D * (eZ * (L * Q * D)) * eD := by
      simp only [mul_assoc]
    _ = D * (eZ * Z) * eD := by rw [← hZ]
    _ = 1 := by rw [heZ, mul_one, heD]

/-- Transporting the second reference row uses only associativity. -/
theorem source_factor (D eZ L₀ L₁ X : M) (hL : L₀ = L₁ * X) :
    D * eZ * L₀ = (D * eZ * L₁) * X := by
  simp only [hL, mul_assoc]

end Monoid

section Matrix
variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- For square matrices over a commutative ring the recovered inverse is
also a right inverse.  No nonzero determinant is silently assumed. -/
theorem inverse_factor_right (D eZ L Q Z eD : Matrix ι ι R)
    (hZ : Z = L * Q * D) (heZ : eZ * Z = 1) (heD : D * eD = 1) :
    Q * (D * eZ * L) = 1 :=
  Matrix.mul_eq_one_comm.mp (inverse_factor_left D eZ L Q Z eD hZ heZ heD)

/-- The factored expression agrees with Mathlib's nonsingular inverse.
The supplied inverse equations contain all invertibility obligations. -/
theorem inverse_factor_eq (D eZ L Q Z eD : Matrix ι ι R)
    (hZ : Z = L * Q * D) (heZ : eZ * Z = 1) (heD : D * eD = 1) :
    D * eZ * L = Q⁻¹ :=
  (Matrix.inv_eq_left_inv (inverse_factor_left D eZ L Q Z eD hZ heZ heD)).symm

end Matrix

section WeightedCongruence
variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]

/-- A scalar inverse and the two inverse diagonal gauges suffice to
invert a weighted alternating numerator with a known Pfaffian adjugate.
This identity does not require computing a matrix determinant. -/
theorem weighted_congruence_inverse_right
    (C Cinv T A : Matrix ι ι F) (w z p : F)
    (hC : C * Cinv = 1) (hT : T * A = p • (1 : Matrix ι ι F))
    (hden : w * z * p ≠ 0) :
    (w • (C * (z • T) * C)) *
      ((w * z * p)⁻¹ • (Cinv * A * Cinv)) = 1 := by
  have hmatrix :
      (C * T * C) * (Cinv * A * Cinv) = p • (1 : Matrix ι ι F) := by
    calc
      _ = C * T * (C * Cinv) * A * Cinv := by simp only [mul_assoc]
      _ = C * (T * A) * Cinv := by rw [hC, mul_one, mul_assoc C]
      _ = _ := by
        rw [hT, Matrix.mul_smul, mul_one, Matrix.smul_mul, hC]
  have hscalar : w * (z * (w * z * p)⁻¹) * p = 1 := by
    calc
      _ = (w * z * p) * (w * z * p)⁻¹ := by ac_rfl
      _ = 1 := mul_inv_cancel₀ hden
  calc
    _ = (w * (z * (w * z * p)⁻¹)) •
        ((C * T * C) * (Cinv * A * Cinv)) := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      congr 1
      ac_rfl
    _ = _ := by rw [hmatrix, smul_smul, hscalar, one_smul]

end WeightedCongruence
end Brent.Paper2.Nonlinear.InverseFactorCancellation
