import Brent.Paper2.Nonlinear.InverseFactorCancellation
import Mathlib.Tactic

/-! Sparse exact normalization of the actual affine receiving numerators.

These identities are valid for arbitrary square matrices with the stated
left inverse. They isolate appearances of the donor inverse into
`K = Q⁻¹` and `J = K * X`. `InverseFactorCancellation` expresses these using
the sparse alternating weighted source. No commutator vanishing is assumed.
The odd identity retains the moving multiplier and its full correction.
-/
namespace Brent.Paper2.Nonlinear.AffineReceivingNormalization

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι F

/-- The normalized multiplier keeps both ruling coefficients. -/
theorem multiplier (K Q X J : M) (u p₀ p₁ : F)
    (hQ : K * Q = 1) (hX : K * X = J) :
    K * (Q + u • (p₀ • (1 : M) - p₁ • X)) =
      1 + u • (p₀ • K - p₁ • J) := by
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sub,
    Matrix.mul_one, hQ, hX]

/-- The first even affine numerator after applying the sparse left inverse. -/
theorem even_zero (K Q X J R₀ D₀ D₁ : M) (u p₀ p₁ a b c A : F)
    (hQ : K * Q = 1) (hX : K * X = J) :
    K * ((Q + u • (p₀ • (1 : M) - p₁ • X)) * R₀ +
      Q * (a • D₀ + (a * (-c-u*p₁) + b*(u*p₀-A)) • D₁)) =
      R₀ + u • ((p₀ • K-p₁ • J) * R₀) + a • D₀ +
        (a * (-c-u*p₁) + b*(u*p₀-A)) • D₁ := by
  rw [Matrix.mul_add, ← mul_assoc K, multiplier K Q X J u p₀ p₁ hQ hX,
    ← mul_assoc K Q, hQ]
  simp only [Matrix.add_mul, Matrix.smul_mul, one_mul]
  abel

/-- The reference numerator has the same normalized multiplier. -/
theorem even_one (K Q X J R₁ D₀ D₁ : M) (u p₀ p₁ a b : F)
    (hQ : K * Q = 1) (hX : K * X = J) :
    K * ((Q + u • (p₀ • (1 : M) - p₁ • X)) * R₁ +
      Q * (b • D₀-a • D₁)) =
      R₁ + u • ((p₀ • K-p₁ • J) * R₁) + b • D₀-a • D₁ := by
  rw [Matrix.mul_add, ← mul_assoc K, multiplier K Q X J u p₀ p₁ hQ hX,
    ← mul_assoc K Q, hQ]
  simp only [Matrix.add_mul, Matrix.smul_mul, one_mul]
  abel

/-- Exact odd cancellation. The corrections occur only as `J*Bₐ + K*Bᵦ`,
with physical scalar `u*(b*p₀-a*p₁)`. No ruling coefficient is inverted. -/
theorem odd (K Q X J R Bₐ Bᵦ : M) (u p₀ p₁ a b q : F)
    (hQ : K * Q = 1) (hX : K * X = J) :
    K * (q • ((Q + u • (p₀ • (1 : M)-p₁ • X)) * R) +
      (Q + u • (p₀ • (1 : M)-p₁ • X)) * (a • Bₐ+b • Bᵦ) +
      u • ((b • X-a • (1 : M)) * (p₀ • Bₐ+p₁ • Bᵦ))) =
      q • (R + u • ((p₀ • K-p₁ • J) * R)) + a • Bₐ+b • Bᵦ +
        (u*(b*p₀-a*p₁)) • (J * Bₐ+K * Bᵦ) := by
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul,
    smul_add, smul_sub, smul_smul, ← mul_assoc, hQ, hX, one_mul]
  module

end Brent.Paper2.Nonlinear.AffineReceivingNormalization
