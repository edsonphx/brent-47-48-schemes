import Mathlib.Algebra.Algebra.Rat
import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-! A rational residue makes every homomorphism from a local rational
algebra a local homomorphism. The residue composite is surjective
because each rational scalar is fixed. -/
namespace Brent.Paper2.Geometry.RationalLocalHom

variable {A S : Type*} [CommRing A] [CommRing S] [Algebra Rat A]

/-- Every ring homomorphism from a rational algebra to the rationals
is surjective on the rational scalars. -/
theorem residue_surjective (ρ : A →+* Rat) : Function.Surjective ρ := by
  intro q
  refine ⟨algebraMap Rat A q, ?_⟩
  simpa only [Algebra.algebraMap_self_apply] using ρ.map_rat_algebraMap q

/-- A rational residue of the target reflects the local structure
of a map out of a local rational algebra. -/
theorem of_residue [IsLocalRing A] (f : A →+* S) (ρ : S →+* Rat) :
    IsLocalHom f := by
  letI : IsLocalHom (ρ.comp f) :=
    IsLocalHom.of_surjective (ρ.comp f) (residue_surjective (ρ.comp f))
  exact isLocalHom_of_comp f ρ

end Brent.Paper2.Geometry.RationalLocalHom
