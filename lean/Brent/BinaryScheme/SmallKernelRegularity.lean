import Brent.LocalDimension
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-! A surjective local-ring map with kernel contained in the square of
the maximal ideal preserves the minimal number of maximal-ideal generators.
The proof lifts a minimum generating set and uses Nakayama. No assertion
about regular local domains or the identification of a particular special
fiber is used. -/
namespace Brent.BinaryScheme
open IsLocalRing

theorem maximalGenerators_le_of_small_kernel
    {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A] [IsNoetherianRing B]
    (f : A →+* B) (hf : Function.Surjective f)
    (hk : RingHom.ker f ≤ (maximalIdeal A)^2) :
    (maximalIdeal A).spanFinrank ≤ (maximalIdeal B).spanFinrank := by
  classical
  letI : IsLocalHom f := IsLocalHom.of_surjective f hf
  obtain ⟨s, hcard, hs⟩ :=
    Submodule.FG.exists_span_set_encard_eq_spanFinrank
       (show (maximalIdeal B : Submodule B B).FG from Ideal.fg_of_isNoetherianRing _)
  let a : B → A := fun b => Classical.choose (hf b)
  have ha (b : B) : f (a b) = b := Classical.choose_spec (hf b)
  let I : Ideal A := Ideal.span (a '' s)
  have hmap : I.map f = maximalIdeal B := by
    have hc : (f : A → B) ∘ a = id := funext ha
    change (Ideal.span (a '' s)).map f = maximalIdeal B
    rw [Ideal.map_span, Set.image_image, hc, Set.image_id]
    exact hs
  have hI : I ≤ maximalIdeal A := by
    rw [← maximalIdeal_comap f]
    exact Ideal.map_le_iff_le_comap.mp hmap.le
  have hm : maximalIdeal A ≤ I ⊔ RingHom.ker f := by
    rw [← Ideal.comap_map_of_surjective' f hf I, hmap, maximalIdeal_comap f]
  have hgen : maximalIdeal A ≤ I ⊔ (maximalIdeal A)^2 :=
    hm.trans (sup_le_sup le_rfl hk)
  have hfirst : (maximalIdeal A)^1 ≤ I ⊔ (maximalIdeal A)^(1+1) := by
    simpa only [pow_one] using hgen
  have hpow : (maximalIdeal A)^1 ≤ I :=
    maximalIdeal_pow_le_of_le_sup_pow_succ (A := A) I 1 hfirst
  have heq : maximalIdeal A = I :=
    le_antisymm (by simpa only [pow_one] using hpow) hI
  apply ENat.coe_le_coe.mp
  calc
    ((maximalIdeal A).spanFinrank : ℕ∞) ≤ (a '' s).encard := by
      rw [heq]
      exact Submodule.spanFinrank_span_le_encard _
    _ ≤ s.encard := Set.encard_image_le _ _
    _ = ((maximalIdeal B).spanFinrank : ℕ∞) := hcard

theorem regular_of_small_kernel
    {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsNoetherianRing A] [IsRegularLocalRing B]
    (f : A →+* B) (hf : Function.Surjective f)
    (hk : RingHom.ker f ≤ (maximalIdeal A)^2) :
    IsRegularLocalRing A := by
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le A
  calc
    ((maximalIdeal A).spanFinrank : WithBot ℕ∞) ≤
        ((maximalIdeal B).spanFinrank : WithBot ℕ∞) :=
      WithBot.coe_le_coe.mpr
        (ENat.coe_le_coe.mpr (maximalGenerators_le_of_small_kernel f hf hk))
    _ = ringKrullDim B := IsRegularLocalRing.spanFinrank_maximalIdeal
    _ ≤ ringKrullDim A := ringKrullDim_le_of_surjective f hf

end Brent.BinaryScheme
