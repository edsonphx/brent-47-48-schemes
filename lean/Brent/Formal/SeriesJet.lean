import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.Data.Finsupp.Antidiagonal
import Mathlib.Data.Matrix.DualNumber

namespace Brent.Formal
open MvPowerSeries Finsupp

section Jet

variable {R : Type} [CommRing R] [Nontrivial R] {W : Type} [DecidableEq W]

theorem coeff_single_mul (w : W) (f g : MvPowerSeries W R) :
    coeff (single w 1) (f * g) =
      constantCoeff f * coeff (single w 1) g + coeff (single w 1) f * constantCoeff g := by
  rw [coeff_mul, Finsupp.antidiagonal_single]
  simp only [Finset.sum_map, Function.Embedding.coe_prodMap, Prod.map, Finset.Nat.antidiagonal_succ,
    zero_add, Finset.Nat.antidiagonal_zero, Finset.sum_cons, Finset.sum_singleton,
    Function.Embedding.coeFn_mk, Function.Embedding.refl_apply, Finsupp.single_zero,
    ← coeff_zero_eq_constantCoeff_apply, Finset.map_singleton]

/-- The first-order jet along the variable `w`. -/
noncomputable def jetAt (w : W) : MvPowerSeries W R →+* DualNumber R where
  toFun f := (constantCoeff f, coeff (single w 1) f)
  map_one' := by
    apply TrivSqZeroExt.ext
    · simp
    · change coeff (single w 1) (1 : MvPowerSeries W R) = 0
      rw [coeff_one, if_neg (by simp)]
  map_mul' f g := by
    apply TrivSqZeroExt.ext
    · simp
    · change coeff (single w 1) (f * g) = _
      rw [coeff_single_mul, DualNumber.snd_mul]
      change _ = constantCoeff f * coeff (single w 1) g + coeff (single w 1) f * constantCoeff g
      ring
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_add' f g := by apply TrivSqZeroExt.ext <;> simp

theorem jetAt_fst (w : W) (f : MvPowerSeries W R) : (jetAt w f).fst = constantCoeff f := rfl

theorem jetAt_snd (w : W) (f : MvPowerSeries W R) : (jetAt w f).snd = coeff (single w 1) f :=
  rfl

theorem jetAt_C (w : W) (r : R) : jetAt w (C r) = TrivSqZeroExt.inl r := by
  apply TrivSqZeroExt.ext
  · simp [jetAt_fst]
  · rw [jetAt_snd, coeff_C, if_neg (by simp)]; rfl

theorem jetAt_X (w v : W) : jetAt w (X v : MvPowerSeries W R) = if v = w then DualNumber.eps else 0 := by
  apply TrivSqZeroExt.ext
  · rw [jetAt_fst, constantCoeff_X]; split_ifs <;> simp
  · rw [jetAt_snd, coeff_X]
    by_cases h : v = w
    · subst h; simp
    · rw [if_neg (fun e => h (Finsupp.single_left_injective one_ne_zero e).symm), if_neg h]; rfl

end Jet

end Brent.Formal
