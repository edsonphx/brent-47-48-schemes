import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Module

/-! Exact quadratic division with a certified right inverse.

The remainder is a scalar matrix. Multiplication by a right inverse of
the shifted matrix therefore leaves one explicit scalar remainder and
a linear matrix polynomial. No spectral decomposition is required. -/
namespace Brent.Paper2.Nonlinear.MatrixQuadraticResolvent

variable {K n : Type*} [CommRing K] [Fintype n] [DecidableEq n]

theorem polynomial_division (X : Matrix n n K) (a c t : K) :
    X * X - c • X - a • (1 : Matrix n n K) =
      (X - (c + t) • (1 : Matrix n n K)) *
        (X + t • (1 : Matrix n n K)) +
      (t * t + c * t - a) • (1 : Matrix n n K) := by
  simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, smul_smul]
  module

/-- The inverse is an explicit input with an algebraic certificate;
the identity does not depend on an implementation of matrix inversion. -/
theorem remainder_mul_right_inverse (X Y : Matrix n n K) (a c t : K)
    (h : (X + t • (1 : Matrix n n K)) * Y = 1) :
    (X * X - c • X - a • (1 : Matrix n n K)) * Y =
      X - (c + t) • (1 : Matrix n n K) +
        (t * t + c * t - a) • Y := by
  rw [polynomial_division X a c t, Matrix.add_mul, mul_assoc, h, mul_one,
    Matrix.smul_mul, Matrix.one_mul]

end Brent.Paper2.Nonlinear.MatrixQuadraticResolvent
