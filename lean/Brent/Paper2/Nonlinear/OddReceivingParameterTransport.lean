import Brent.Paper2.Nonlinear.OddReferenceCorrectionAlgebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact receiving coordinates under exchange of the source parity
pairs. The common multiplier and both odd rows use the same scalar.
Only the marked denominator and the original odd row weight are
cancelled; no receiving commutator is assumed. -/
namespace Brent.Paper2.Nonlinear.OddReceivingParameterTransport

variable {F n : Type*} [Field F] [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n F

/-- The transformed trace relation determines the coefficient of the
second donor in the new even row. The odd weight need not be a unit
for this scalar identity. -/
theorem even_coefficient
    (A σ E H u q m₀ m₁ m₂ t₀ t₁ : F)
    (ht : H * u - 1 ≠ 0)
    (htrace : (H * u - 1) * (m₁ + σ * m₀ + A * m₂) =
      E * u * (t₀ * m₀ + t₁ * m₂)) :
    (-m₀ / (q * (H * u - 1))) * (-σ + (E * u / (H * u - 1)) * t₀) +
      (-m₂ / (q * (H * u - 1))) * ((E * u / (H * u - 1)) * t₁ - A) =
        -m₁ / (q * (H * u - 1)) := by
  have hc : m₀ * (-σ + (E * u / (H * u - 1)) * t₀) +
      m₂ * ((E * u / (H * u - 1)) * t₁ - A) = m₁ := by
    apply (mul_left_cancel₀ ht)
    field_simp [ht]
    linear_combination -htrace
  calc
    _ = -(m₀ * (-σ + (E * u / (H * u - 1)) * t₀) +
        m₂ * ((E * u / (H * u - 1)) * t₁ - A)) /
          (q * (H * u - 1)) := by ring
    _ = _ := by rw [hc]

/-- Conjugation can be kept as an explicit common row factor. This
identity therefore does not require an inverse for that factor. -/
theorem multiplier_transport (C C' U : M) (E H u : F)
    (ht : H * u - 1 ≠ 0)
    (hC : E • (U * C') + H • U + C * U = 0) :
    (1 + u • C) * U =
      (-(H * u - 1)) • (U * (1 + (E * u / (H * u - 1)) • C')) := by
  have hm := congrArg (fun T : M => u • T) hC
  simp only [smul_add, smul_smul, smul_zero] at hm
  have hcancel : (-(H * u - 1)) * (E * u / (H * u - 1)) = -(E * u) := by
    field_simp [ht]
  have hlin : U + u • (C * U) =
      (-(H * u - 1)) • U + (-(E * u)) • (U * C') := by
    calc
      _ = ((u * E) • (U * C') + (u * H) • U + u • (C * U)) +
          (-(H * u - 1)) • U + (-(E * u)) • (U * C') := by module
      _ = _ := by rw [hm]; simp
  calc
    _ = U + u • (C * U) := by simp only [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
    _ = _ := hlin
    _ = _ := by
      simp only [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
        smul_add, smul_smul, hcancel]

/-- Both odd receiving rows transform to even rows with the common
factor `-q*t`. The row and column gauges are retained explicitly. -/
theorem odd_row_transport
    (M₀ M₁ U V R D₀ D₁ : M) (q t m₀ m₁ : F)
    (hq : q ≠ 0) (ht : t ≠ 0)
    (hM : M₀ * U = (-t) • (U * M₁)) :
    q • (M₀ * (U * R * V)) + m₀ • (U * D₀ * V) + m₁ • (U * D₁ * V) =
      (-q * t) • (U * (M₁ * R + (-m₀ / (q * t)) • D₀ +
        (-m₁ / (q * t)) • D₁) * V) := by
  have hcancel (x : F) : (-q * t) * (-x / (q * t)) = x := by
    field_simp [hq, ht]
  have hb : M₀ * (U * R * V) = (-t) • (U * (M₁ * R) * V) := by
    calc
      _ = (M₀ * U) * R * V := by simp only [mul_assoc]
      _ = _ := by rw [hM]; simp only [Matrix.smul_mul, mul_assoc]
  have hsign : q * (-t) = -q * t := by ring
  simp only [hb, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_add, smul_smul, hcancel, hsign]

end Brent.Paper2.Nonlinear.OddReceivingParameterTransport
