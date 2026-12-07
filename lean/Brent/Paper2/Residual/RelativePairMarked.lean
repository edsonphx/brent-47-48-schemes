import Brent.Formal.SeparableLift
import Brent.Paper2.Residual.AnchorSpectrum
import Brent.Paper2.Residual.RelativePairJets
import Brent.Paper2.Residual.RationalAnchorPowerReduction
import Mathlib.RingTheory.MvPowerSeries.Inverse

/-! The marked generator and reference of the relative pair chart.
A unit-reflecting specialization at the original anchor lifts both
separability of the generator and invertibility of the reference. -/
namespace Brent.Paper2.Residual.RelativePairChart

variable {A : Type*} [CommRing A] (π : A →+* Rat) (f : Rat →+* A)
  (x : Fin 176 → A) (hx : ∀ i, π (x i) = 0)

private theorem mark_comp : π.comp f = RingHom.id Rat :=
  Subsingleton.elim _ _

private theorem mark_coords : π ∘ x = 0 :=
  funext hx

/-- The relative pair generator has simple spectrum over a centered chart. -/
theorem generator_separable (reflect : ∀ a, IsUnit (π a) → IsUnit a) (g : Fin 2) :
    (gen f x g).charpoly.Separable := by
  have hsurj : Function.Surjective π := fun r =>
    ⟨f r, DFunLike.congr_fun (mark_comp π f) r⟩
  apply Brent.Formal.SeparableLift.separable_of_map π hsurj reflect
    (Matrix.charpoly_monic _)
  rw [← Matrix.charpoly_map, map_gen, mark_comp π f, mark_coords π x hx, gen_zero]
  exact AnchorSpectrum.anchor_separable g

/-- The relative pair reference is a unit over a centered chart. -/
theorem reference_isUnit (reflect : ∀ a, IsUnit (π a) → IsUnit a) (g : Fin 2) :
    IsUnit (ref f x g) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply reflect
  rw [← RingHom.map_det, map_ref, mark_comp π f, mark_coords π x hx, ref_zero]
  exact isUnit_iff_ne_zero.mpr (RationalAnchorReduction.reference_det_ne_zero g)

open MvPowerSeries in
/-- Both marked conditions hold on the actual completed relative pair chart. -/
theorem formal_marked_conditions (g : Fin 2) :
    (gen (C : Rat →+* MvPowerSeries (Fin 176) Rat) X g).charpoly.Separable ∧
      IsUnit (ref (C : Rat →+* MvPowerSeries (Fin 176) Rat) X g) := by
  have reflect (a : MvPowerSeries (Fin 176) Rat) (ha : IsUnit (constantCoeff a)) :
      IsUnit a := isUnit_iff_constantCoeff.mpr ha
  exact ⟨generator_separable constantCoeff C X constantCoeff_X reflect g,
    reference_isUnit constantCoeff C X constantCoeff_X reflect g⟩

end Brent.Paper2.Residual.RelativePairChart
