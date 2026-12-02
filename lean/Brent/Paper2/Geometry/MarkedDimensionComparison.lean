import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic

/-! Dimension comparison with a marked formal presentation.
A local map of Noetherian local rings which generates the target
maximal ideal by extension cannot increase Krull dimension. The
proof uses actual systems of parameters, not tangent dimensions.
Flatness or a full comparison of inverse limits is not needed for
this direction of the completion comparison. -/
namespace Brent.Paper2.Geometry.MarkedDimensionComparison

variable {A S : Type*} [CommRing A] [CommRing S]
  [IsLocalRing A] [IsLocalRing S]
  [IsNoetherianRing A] [IsNoetherianRing S]

theorem radical_eq_maximal_of_minimal
    {I : Ideal A} (hI : IsLocalRing.maximalIdeal A ∈ I.minimalPrimes) :
    I.radical = IsLocalRing.maximalIdeal A := by
  apply le_antisymm
  · exact (Ideal.IsPrime.radical_le_iff inferInstance).mpr hI.1.2
  · rw [Ideal.radical_eq_sInf]
    apply le_sInf
    intro P hP
    have hle : P ≤ IsLocalRing.maximalIdeal A :=
      IsLocalRing.le_maximalIdeal hP.2.ne_top
    have he := hI.2 ⟨hP.2,hP.1⟩ hle
    exact he

/-- Extending a system of parameters along a map generating the
maximal ideal gives a system of parameters of no greater length. -/
theorem dim_le (f : A →+* S)
    (hm : (IsLocalRing.maximalIdeal A).map f=IsLocalRing.maximalIdeal S) :
    ringKrullDim S ≤ ringKrullDim A := by
  classical
  obtain ⟨s,hs,hcard⟩ := Ideal.exists_finset_card_eq_height_of_isNoetherianRing
    (IsLocalRing.maximalIdeal A)
  let I : Ideal A := Ideal.span (s : Set A)
  let J : Ideal S := I.map f
  have hrad : I.radical=IsLocalRing.maximalIdeal A :=
    radical_eq_maximal_of_minimal hs
  have hJ : J ≤ IsLocalRing.maximalIdeal S := by
    rw [← hm]
    exact Ideal.map_mono hs.1.2
  have hradJ : J.radical=IsLocalRing.maximalIdeal S := by
    apply le_antisymm
    · exact (Ideal.IsPrime.radical_le_iff inferInstance).mpr hJ
    · rw [← hm,← hrad]
      exact Ideal.map_radical_le (f:=f) (I:=I)
  have hmin : IsLocalRing.maximalIdeal S ∈ J.minimalPrimes := by
    refine ⟨⟨inferInstance,hJ⟩,?_⟩
    intro p hp hp'
    have hr := (Ideal.IsPrime.radical_le_iff hp.1).mpr hp.2
    simpa [hradJ] using hr
  have hspan : J=Ideal.span (s.image f : Set S) := by
    change (Ideal.span (s : Set A)).map f=Ideal.span (s.image f : Set S)
    rw [Ideal.map_span,Finset.coe_image]
  have hbound : (IsLocalRing.maximalIdeal S).height ≤ (s.image f).card := by
    apply Ideal.height_le_card_of_mem_minimalPrimes_span_finset
    rwa [← hspan]
  have hcards : ((s.image f).card : ℕ∞) ≤ (s.card : ℕ∞) := by
    exact_mod_cast Finset.card_image_le (s:=s) (f:=f)
  have hh := hbound.trans hcards
  rw [hcard] at hh
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
    ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
  exact WithBot.coe_le_coe.mpr hh

end Brent.Paper2.Geometry.MarkedDimensionComparison
