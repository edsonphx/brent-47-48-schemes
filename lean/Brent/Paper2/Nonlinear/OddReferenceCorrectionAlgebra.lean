import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-! Exact transport of a donor correction after exchanging its two
parity pairs.  The proof combines the two donor-division equations;
it does not assume any receiving commutator vanishes. -/
namespace Brent.Paper2.Nonlinear.OddReferenceCorrectionAlgebra

variable {F ι : Type*} [CommRing F] [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι F

/-- The correction for the other donor reference is affine in the
original correction.  This is its denominator-cleared identity.  The
two matrix hypotheses are precisely the two rows of donor division.
No commutation of `X` and `Y` is required for this identity. -/
theorem cleared_transport (Q X Y : M)
    (A σ α β γ δ η₀ η₁ η₂ l₀ l₁ t₀ t₁ : F)
    (h₀ : Q * (η₀ • Y + η₁ • (1 : M)) =
      X * (α • Y + β • (1 : M)) - (A * δ) • (1 : M))
    (h₁ : Q * (η₂ • Y - η₀ • (1 : M)) =
      X * (γ • Y - α • (1 : M)) + δ • Y)
    (hplane : β + σ * α + A * γ = 0)
    (hlinear : t₀ * α + t₁ * γ + l₀ = 0)
    (hscale : t₁ * δ + l₁ = 0) :
    (η₁ + σ * η₀ + A * η₂) • (Q * (t₁ • (1 : M) + t₀ • Y)) +
      (t₀ * η₀ + t₁ * η₂) • (Q * (Y^2 - σ • Y - A • (1 : M))) +
      (l₁ • (1 : M) + l₀ • X) * (Y^2 - σ • Y - A • (1 : M)) = 0 := by
  let D₀ := Q * (η₀ • Y + η₁ • (1 : M)) -
    X * (α • Y + β • (1 : M)) + (A * δ) • (1 : M)
  let D₁ := Q * (η₂ • Y - η₀ • (1 : M)) -
    X * (γ • Y - α • (1 : M)) - δ • Y
  have hd₀ : D₀ = 0 := by
    dsimp [D₀]
    rw [h₀]
    abel
  have hd₁ : D₁ = 0 := by
    dsimp [D₁]
    rw [h₁]
    abel
  let U := t₀ • Y + t₁ • (1 : M)
  let V := t₁ • Y + (A * t₀ - σ * t₁) • (1 : M)
  let q := Y^2 - σ • Y - A • (1 : M)
  change (η₁ + σ * η₀ + A * η₂) • (Q * (t₁ • (1 : M) + t₀ • Y)) +
    (t₀ * η₀ + t₁ * η₂) • (Q * q) + (l₁ • (1 : M) + l₀ • X) * q = 0
  calc
    _ = D₀ * U + D₁ * V +
      (t₀ * α + t₁ * γ + l₀) • (X * q) +
      (β + σ * α + A * γ) • (X * U) +
      (t₁ * δ + l₁) • q := by
        simp only [D₀, D₁, U, V, q, pow_two,
          Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
          smul_add, smul_sub, smul_smul, add_smul, sub_smul, ← mul_assoc]
        module
    _ = 0 := by rw [hd₀, hd₁, hlinear, hplane, hscale]; simp

/-- Cancel only the certified source factors.  Neither scalar `E`
nor scalar `H` needs to be invertible. -/
theorem cancel_transport (Q R S P eQ eR : M) (E H : F)
    (hQ : eQ * Q = 1) (hR : R * eR = 1)
    (h : E • (Q * S) + H • (Q * R) + P * R = 0) :
    E • (S * eR) + H • (1 : M) + eQ * P = 0 := by
  have hh := congrArg (fun T : M => eQ * T * eR) h
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, ← mul_assoc, hQ, one_mul, mul_zero, zero_mul] at hh
  simpa only [mul_assoc, hR, mul_one] using hh

/-- A denominator-free equality of the two moving multipliers.
This controls the deformation parameter under the odd-reference change. -/
theorem multiplier_transport (C C' : M) (E H u : F)
    (h : E • C' + H • (1 : M) + C = 0) :
    (H * u - 1) • (1 : M) + (E * u) • C' = -(1 + u • C) := by
  have hh := congrArg (fun T : M => u • T) h
  simp only [smul_add, smul_smul, smul_zero] at hh
  calc
    _ = ((u * E) • C' + (u * H) • (1 : M) + u • C) - (1 + u • C) := by module
    _ = _ := by rw [hh]; simp

/-- Relate the boundary-normalized correction to the original ruling
without dividing by either ruling coefficient or boundary scalar. -/
theorem ruling_transport (qInv X : M) (l₀ l₁ p₀ p₁ : F)
    (h : l₀ * p₀ + l₁ * p₁ = 0) :
    l₁ • (qInv * (p₀ • (1 : M) - p₁ • X)) =
      p₀ • (qInv * (l₁ • (1 : M) + l₀ • X)) := by
  apply sub_eq_zero.mp
  calc
    _ = -((l₀ * p₀ + l₁ * p₁) • (qInv * X)) := by
      simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul,
        Matrix.mul_one, smul_add, smul_sub, smul_smul]
      module
    _ = 0 := by rw [h]; simp

/-- The reverse second donor-division row has a direct syzygy in
the original two rows.  Products are kept in their original order,
so even this reverse-row identity needs no commutation of `X` and `Y`. -/
theorem reverse_second_row (Q X Y : M)
    (A σ α β γ δ η₀ η₁ η₂ : F)
    (h₀ : Q * (η₀ • Y + η₁ • (1 : M)) =
      X * (α • Y + β • (1 : M)) - (A * δ) • (1 : M))
    (h₁ : Q * (η₂ • Y - η₀ • (1 : M)) =
      X * (γ • Y - α • (1 : M)) + δ • Y)
    (hplane : β + σ * α + A * γ = 0) :
    ((γ * η₀ - α * η₂) • X + (δ * η₀) • (1 : M)) *
        (Y^2 - σ • Y - A • (1 : M)) +
      (γ * (η₁ + σ * η₀ + A * η₂)) • (X * Y) +
      (δ * (η₁ + σ * η₀ + A * η₂)) • Y -
      (α * (η₁ + σ * η₀ + A * η₂)) • X = 0 := by
  let D₀ := Q * (η₀ • Y + η₁ • (1 : M)) -
    X * (α • Y + β • (1 : M)) + (A * δ) • (1 : M)
  let D₁ := Q * (η₂ • Y - η₀ • (1 : M)) -
    X * (γ • Y - α • (1 : M)) - δ • Y
  have hd₀ : D₀ = 0 := by dsimp [D₀]; rw [h₀]; abel
  have hd₁ : D₁ = 0 := by dsimp [D₁]; rw [h₁]; abel
  calc
    _ = D₀ * (η₂ • Y - η₀ • (1 : M)) -
        D₁ * (η₀ • Y + η₁ • (1 : M)) +
        (β + σ * α + A * γ) •
          (X * (η₂ • Y - η₀ • (1 : M))) := by
      simp only [D₀, D₁, pow_two, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul, smul_add, smul_sub, smul_smul,
        add_smul, sub_smul, ← mul_assoc]
      module
    _ = 0 := by rw [hd₀, hd₁, hplane]; simp

/-- The transformed even trace relation follows directly from the
two odd boundary rows and the original eta coefficients. -/
theorem receiving_plane_transport
    (A σ α β γ δ η₀ η₁ η₂ l₀ l₁ t₀ t₁ a x u : F)
    (hplane : β + σ * α + A * γ = 0)
    (hlinear : t₀ * α + t₁ * γ + l₀ = 0)
    (hscale : t₁ * δ + l₁ = 0) :
    let q := 1 + a * l₀ + x * l₁
    let m₀ := a * α + u * (q - 1) * η₀
    let m₁ := a * β - x * A * δ + u * (q - 1) * η₁
    let m₂ := a * γ + x * δ + u * (q - 1) * η₂
    let E := η₁ + σ * η₀ + A * η₂
    let H := t₀ * η₀ + t₁ * η₂
    (H * u - 1) * (m₁ + σ * m₀ + A * m₂) =
      E * u * (t₀ * m₀ + t₁ * m₂) := by
  dsimp only
  have htrace :
      (a * β - x * A * δ + u * (a * l₀ + x * l₁) * η₁) +
        σ * (a * α + u * (a * l₀ + x * l₁) * η₀) +
        A * (a * γ + x * δ + u * (a * l₀ + x * l₁) * η₂) =
      u * (a * l₀ + x * l₁) * (η₁ + σ * η₀ + A * η₂) := by
    linear_combination a * hplane
  have hdual :
      t₀ * (a * α + u * (a * l₀ + x * l₁) * η₀) +
        t₁ * (a * γ + x * δ + u * (a * l₀ + x * l₁) * η₂) =
      ((t₀ * η₀ + t₁ * η₂) * u - 1) * (a * l₀ + x * l₁) := by
    linear_combination a * hlinear + x * hscale
  have hq : 1 + a * l₀ + x * l₁ - 1 = a * l₀ + x * l₁ := by ring
  rw [hq, htrace, hdual]
  ring

end Brent.Paper2.Nonlinear.OddReferenceCorrectionAlgebra
