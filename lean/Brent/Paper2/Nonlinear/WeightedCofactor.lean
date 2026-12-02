import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic

/-! Determinant weights in a common left normalization of the raw cross.

The two diagonal factors need not have equal determinant. Keeping their
weights makes the transport valid over every commutative ring, including
at singular factors. No physical cross vanishing is asserted here.
-/
namespace Brent.Paper2.Nonlinear.WeightedCofactor

variable {F ι : Type*} [CommRing F] [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι F

theorem adjugate_cancel_right (Q R P : M) :
    (Q * R).adjugate * (Q * P) = Q.det • (R.adjugate * P) := by
  rw [Matrix.adjugate_mul_distrib]
  calc
    _ = (R.adjugate * (Q.adjugate * Q)) * P := by noncomm_ring
    _ = _ := by
      rw [Matrix.adjugate_mul, Matrix.mul_smul, mul_one, Matrix.smul_mul]

/-- Transport one off-diagonal raw cross block through its two even
left factors. The first summand carries the opposite block determinant. -/
theorem raw_cross_left_factor (Q₀ Q₁ A₀ A₁ R₀ R₁ O : M) :
    (Q₀ * O) * (Q₁ * R₁).adjugate * (Q₁ * A₁) -
      (Q₀ * A₀) * (Q₀ * R₀).adjugate * (Q₀ * O) =
    Q₀ * (Q₁.det • (O * R₁.adjugate * A₁) -
      Q₀.det • (A₀ * R₀.adjugate * O)) := by
  rw [mul_assoc (Q₀ * O) (Q₁ * R₁).adjugate (Q₁ * A₁),
    adjugate_cancel_right,
    mul_assoc (Q₀ * A₀) (Q₀ * R₀).adjugate (Q₀ * O),
    adjugate_cancel_right]
  simp only [Matrix.mul_smul, Matrix.mul_sub, mul_assoc]

end Brent.Paper2.Nonlinear.WeightedCofactor
