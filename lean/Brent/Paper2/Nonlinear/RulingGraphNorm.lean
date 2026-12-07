import Mathlib.Tactic.Ring

/-! A denominator-free norm identity for the original graph ruling
numerators. The five scalar inputs are independent, and the statement
holds over every commutative ring, including the singular boundary. -/
namespace Brent.Paper2.Nonlinear.RulingGraphNorm
variable {R : Type*} [CommRing R]

/-- The original two boundary numerators have a factored quadratic norm. -/
theorem boundary_ratio_norm (A u v x z : R) :
    let h := u + v
    let d := u * v - A * x^2
    let F := 4 * d * (z + 1)^2 - h^2 * z * (z + 2)
    let a := F - 2 * d * (z + 1) * (z + 2)
    let b := h * z * (z + 2)
    let N := 2 * (-(a * u + b * d)) * (z + 1) + z * h * (a + b * v)
    let lv := (z + 1) * (F - 4 * d * (z + 1) * (z + 2)) +
      z^2 * h^2 * (z + 2)
    let D := A * x * (lv + F * (z + 1))
    (v - u) * N * D - A * x * N^2 + x * D^2 =
      -A * x * d * z^2 * F^2 := by
  dsimp only
  ring

/-- A nonzero quadratic norm of two boundary coefficients makes both
the second coefficient and the induced Mobius discriminant nonzero. -/
theorem units_of_boundary_relation {K : Type*} [Field K]
    (A c a b p : K)
    (hn : A * a^2 - c * a * b - b^2 ≠ 0)
    (hr : a + p * b = 0) :
    b ≠ 0 ∧ p * c + A * p^2 - 1 ≠ 0 := by
  have ha : a = -(p * b) := eq_neg_of_add_eq_zero_left hr
  have he : (p * c + A * p^2 - 1) * b^2 =
      A * a^2 - c * a * b - b^2 := by
    rw [ha]
    ring
  have hf : (p * c + A * p^2 - 1) * b^2 ≠ 0 := by
    rw [he]
    exact hn
  constructor
  · intro hb
    apply hf
    simp [hb]
  · intro hp
    apply hf
    simp [hp]

end Brent.Paper2.Nonlinear.RulingGraphNorm
