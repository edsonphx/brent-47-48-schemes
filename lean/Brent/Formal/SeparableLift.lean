import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Nakayama

/-! Separability of a monic polynomial lifts from a residue ring along a
surjective ring homomorphism that reflects units. This is how a unit
discriminant at the anchor gives simple spectrum on the whole formal
chart. The proof is Nakayama's lemma for the finite free algebra
`A[X]/(p)`; no discriminant or resultant is computed. -/
namespace Brent.Formal.SeparableLift

open Polynomial

variable {A k : Type*} [CommRing A] [CommRing k]

/-- The kernel of a unit-reflecting map lies in the Jacobson radical. -/
theorem ker_le_jacobson (π : A →+* k) (reflect : ∀ a, IsUnit (π a) → IsUnit a) :
    RingHom.ker π ≤ Ideal.jacobson ⊥ := by
  intro x hx
  rw [Ideal.mem_jacobson_bot]
  intro y
  apply reflect
  rw [map_add, map_mul, RingHom.mem_ker.mp hx, zero_mul, zero_add, map_one]
  exact isUnit_one

/-- Lifting separability of a monic polynomial. -/
theorem separable_of_map (π : A →+* k) (hsurj : Function.Surjective π)
    (reflect : ∀ a, IsUnit (π a) → IsUnit a)
    {p : A[X]} (hp : p.Monic) (hs : (p.map π).Separable) : p.Separable := by
  classical
  obtain ⟨a₀, b₀, h₀⟩ := (separable_def' _).mp hs
  obtain ⟨a, rfl⟩ := Polynomial.map_surjective π hsurj a₀
  obtain ⟨b, rfl⟩ := Polynomial.map_surjective π hsurj b₀
  obtain ⟨u, hu⟩ : ∃ u : A[X], u = a * p + b * derivative p := ⟨_, rfl⟩
  have hu1 : u.map π = 1 := by
    rw [hu, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
      ← Polynomial.derivative_map]
    exact h₀
  have hcoeff : ∀ n, (u - 1).coeff n ∈ RingHom.ker π := by
    intro n
    rw [RingHom.mem_ker, ← Polynomial.coeff_map, Polynomial.map_sub, hu1,
      Polynomial.map_one, sub_self, Polynomial.coeff_zero]
  haveI : Module.Finite A (AdjoinRoot p) := hp.finite_adjoinRoot
  have hsmall : ∀ q : AdjoinRoot p,
      AdjoinRoot.mk p (u - 1) * q ∈
        (RingHom.ker π) • (⊤ : Submodule A (AdjoinRoot p)) := by
    intro q
    rw [(u - 1).as_sum_support_C_mul_X_pow, map_sum, Finset.sum_mul]
    refine Submodule.sum_mem _ (fun n _ => ?_)
    have he : AdjoinRoot.mk p (C ((u - 1).coeff n) * X ^ n) * q =
        (u - 1).coeff n • (AdjoinRoot.mk p (X ^ n) * q) := by
      rw [map_mul, mul_assoc, Algebra.smul_def, AdjoinRoot.algebraMap_eq,
        AdjoinRoot.mk_C]
    rw [he]
    exact Submodule.smul_mem_smul (hcoeff n) Submodule.mem_top
  have htop : (⊤ : Submodule A (AdjoinRoot p)) ≤
      LinearMap.range (LinearMap.mulLeft A (AdjoinRoot.mk p u)) := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
      (ker_le_jacobson π reflect) ?_
    intro q _
    have hq : q = AdjoinRoot.mk p u * q + -(AdjoinRoot.mk p (u - 1) * q) := by
      rw [map_sub, map_one]
      ring
    rw [hq]
    exact Submodule.add_mem_sup (LinearMap.mem_range.mpr ⟨q, rfl⟩)
      (Submodule.neg_mem _ (hsmall q))
  obtain ⟨c, hc⟩ := LinearMap.mem_range.mp (htop (Submodule.mem_top (x := (1 : AdjoinRoot p))))
  obtain ⟨c', rfl⟩ := AdjoinRoot.mk_surjective c
  have hc' : AdjoinRoot.mk p (u * c') = AdjoinRoot.mk p 1 := by
    rw [map_mul, map_one]
    exact hc
  obtain ⟨d, hd⟩ := AdjoinRoot.mk_eq_mk.mp hc'
  refine (separable_def' p).mpr ⟨c' * a - d, c' * b, ?_⟩
  linear_combination hd - c' * hu

end Brent.Formal.SeparableLift
