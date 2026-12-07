import Brent.Paper2.Geometry.RationalMark
import Mathlib.RingTheory.Ideal.Height

/-! Localizing a local algebra at the kernel of its rational mark
preserves its Krull dimension. This supplies the comparison needed
when an ordered root tower is adjoined over an already local tower. -/
namespace Brent.Paper2.Geometry.AffinePrimeImage

variable {k A : Type*} [Field k] [CommRing A] [IsLocalRing A] [Algebra k A]

theorem local_mark_dimension (ρ : A →ₐ[k] k) :
    ringKrullDim (Localization.AtPrime (mark ρ))=ringKrullDim A := by
  have hsurj : Function.Surjective ρ.toRingHom := by
    intro q
    refine ⟨algebraMap k A q,?_⟩
    simpa only [Algebra.algebraMap_self_apply] using ρ.commutes q
  have hm : mark ρ=IsLocalRing.maximalIdeal A :=
    IsLocalRing.ker_eq_maximalIdeal ρ.toRingHom hsurj
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (mark ρ)
    (Localization.AtPrime (mark ρ)),hm,
    IsLocalRing.maximalIdeal_height_eq_ringKrullDim]

end Brent.Paper2.Geometry.AffinePrimeImage
