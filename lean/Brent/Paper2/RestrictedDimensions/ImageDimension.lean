import Brent.Paper2.GermFamily
import Brent.Paper2.Geometry.RationalClosedPoint
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Localization.FractionRing

/-! Dimension of an actual scheme-theoretic affine image.
The upper bound is via Noether normalization and transcendence degree,
not the invalid assertion that arbitrary ring inclusions bound Krull dimension.
The lower bound uses a local map out of the image quotient itself. -/
namespace Brent.Paper2.RestrictedDimensions
open MvPolynomial IsLocalRing
open Brent.Paper2.GermFamily
open scoped BigOperators
noncomputable section

section Upper
variable {k A F : Type} [Field k] [CommRing A] [IsDomain A]
  [Algebra k A] [Algebra.FiniteType k A]
  [CommRing F] [IsDomain F] [Algebra k F]

/-- Noether normalization converts an embedding into a bounded-transcendence
domain into a bound for the actual finite-type coordinate ring. -/
theorem affine_dimension_le_of_trdeg (f : A →ₐ[k] F)
    (hf : Function.Injective f) (n : Nat) (ht : Algebra.trdeg k F ≤ n) :
    ringKrullDim A ≤ n := by
  classical
  obtain ⟨m,g,hg,hint⟩ := exists_integral_inj_algHom_of_fg k A
  have hai := (MvPolynomial.algebraicIndependent_X (Fin m) k).map'
    (f := f.comp g) (hf.comp hg)
  have hcard := hai.cardinalMk_le_trdeg.trans ht
  have hmn : m ≤ n := by
    simpa only [Cardinal.mk_fin, Nat.cast_le] using hcard
  let P := MvPolynomial (Fin m) k
  let h : P →+* A := g.toRingHom
  letI : Algebra P A := h.toAlgebra
  letI : Algebra.IsIntegral P A := ⟨hint⟩
  have hu : ringKrullDim A ≤ ringKrullDim P := by
    apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap h)
    intro x y hxy
    obtain ⟨hle,z,hzy,hzx⟩ := SetLike.lt_iff_le_and_exists.mp
      (show x.asIdeal < y.asIdeal from hxy)
    exact Ideal.comap_lt_comap_of_integral_mem_sdiff hle ⟨hzy,hzx⟩
      (Algebra.IsIntegral.isIntegral z)
  have hp : ringKrullDim P = m := by
    simp [P,MvPolynomial.ringKrullDim_of_isNoetherianRing,ringKrullDim_eq_zero_of_field]
  rw [hp] at hu
  exact hu.trans (by exact_mod_cast hmn)

end Upper

/-- A localization at the origin still has exactly n algebraically independent
parameters; algebraicity of the localization prevents extra parameters. -/
theorem germ_trdeg (k : Type) [Field k] (n : Nat) :
    Algebra.trdeg k (Germ k n) = n := by
  let P := MvPolynomial (Fin n) k
  letI : Algebra.IsAlgebraic P (Germ k n) :=
    IsLocalization.isAlgebraic (Germ k n) (idealOfVars (Fin n) k).primeCompl
  letI : FaithfulSMul P (Germ k n) :=
    (faithfulSMul_iff_algebraMap_injective P (Germ k n)).2
      (IsLocalization.injective _ (idealOfVars (Fin n) k).primeCompl_le_nonZeroDivisors)
  have h := (IsTranscendenceBasis.mvPolynomial (Fin n) k).algebraMap_comp
    (S := P) (A := Germ k n)
  simpa using h.cardinalMk_eq_trdeg.symm

section Image
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  [Algebra.FiniteType k A] {n : Nat}
variable (f : A →ₐ[k] Germ k n)

/-- The closure of the affine image is defined by its actual prime kernel. -/
abbrev ImageRing := A ⧸ RingHom.ker f.toRingHom

instance image_prime : (RingHom.ker f.toRingHom).IsPrime := RingHom.ker_isPrime _

def imageEmbed : ImageRing f →ₐ[k] Germ k n :=
  Ideal.Quotient.liftₐ _ f (fun _ h => h)

@[simp] theorem imageEmbed_mk (a : A) :
    imageEmbed f (Ideal.Quotient.mk _ a) = f a := rfl

theorem imageEmbed_injective : Function.Injective (imageEmbed f) := by
  intro x y h
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
  apply sub_eq_zero.mp
  rw [← map_sub,Ideal.Quotient.eq_zero_iff_mem,RingHom.mem_ker,map_sub,sub_eq_zero]
  exact h

theorem image_dimension_upper : ringKrullDim (ImageRing f) ≤ n :=
  affine_dimension_le_of_trdeg (imageEmbed f) (imageEmbed_injective f) n
    (germ_trdeg k n).le

def imageResidue : ImageRing f →ₐ[k] k :=
  ({ residue k n with commutes' := residue_algebraMap_k k n } :
    Germ k n →ₐ[k] k).comp (imageEmbed f)

instance image_mark_prime : (RingHom.ker (imageResidue f).toRingHom).IsPrime :=
  RingHom.ker_isPrime _

abbrev ImageLocal := Localization.AtPrime (RingHom.ker (imageResidue f).toRingHom)

theorem image_local_global :
    ringKrullDim (ImageLocal f) = ringKrullDim (ImageRing f) :=
  Brent.Paper2.Geometry.RationalClosedPoint.local_eq_global (imageResidue f)

theorem image_den_unit (z : (RingHom.ker (imageResidue f).toRingHom).primeCompl) :
    IsUnit (imageEmbed f z) :=
  isUnit_of_residue_ne_zero k n z.2

def imageLocalPull : ImageLocal f →+* Germ k n :=
  IsLocalization.lift (M := (RingHom.ker (imageResidue f).toRingHom).primeCompl)
    (image_den_unit f)

theorem imageLocalPull_map (z : ImageRing f) :
    imageLocalPull f (algebraMap _ (ImageLocal f) z) = imageEmbed f z :=
  IsLocalization.lift_eq _ _

theorem imageLocalPull_mem {a : ImageLocal f} (ha : a ∈ maximalIdeal (ImageLocal f)) :
    imageLocalPull f a ∈ maximalIdeal (Germ k n) := by
  let P := RingHom.ker (imageResidue f).toRingHom
  obtain ⟨⟨z,s⟩,rfl⟩ := IsLocalization.mk'_surjective P.primeCompl a
  have hz : z ∈ P := by
    rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff (ImageLocal f) P,
      ← IsLocalization.mk'_spec (ImageLocal f) z s]
    exact Ideal.mul_mem_right _ _ ha
  have he := congrArg (imageLocalPull f) (IsLocalization.mk'_spec (ImageLocal f) z s)
  rw [map_mul,imageLocalPull_map,imageLocalPull_map] at he
  have hres := congrArg (residue k n) he
  rw [map_mul] at hres
  have hz0 : residue k n (imageEmbed f z) = 0 := hz
  have hs0 : residue k n (imageEmbed f s) ≠ 0 := s.2
  rw [hz0] at hres
  have hzero := (mul_eq_zero.mp hres).resolve_right hs0
  rw [mem_maximalIdeal,mem_nonunits_iff]
  intro hu
  exact (hu.map (residue k n)).ne_zero hzero

instance imageLocalPull_isLocalHom : IsLocalHom (imageLocalPull f) where
  map_nonunit a ha := by
    by_contra hna
    exact (mem_maximalIdeal _).mp
      (imageLocalPull_mem f ((mem_maximalIdeal _).mpr hna)) ha

/-- First-order coordinate combinations in the actual image suffice.
The hypothesis is a first-order *surjectivity* witness, not an assumed
dimension. The resulting dimension inequality is the local-ring one. -/
theorem image_dimension_lower_of_full_jet
    (hs : ∀ j : Fin n, ∃ a : A, residue k n (f a) = 0 ∧
      param k n j - f a ∈ maximalIdeal (Germ k n) ^ 2) :
    (n : WithBot ℕ∞) ≤ ringKrullDim (ImageRing f) := by
  rw [← image_local_global f]
  refine (le_ringKrullDim_affineGerm k n).trans ?_
  apply ringKrullDim_le_of_maximalIdeal_le (A := ImageLocal f) (B := Germ k n)
    (imageLocalPull f)
  have hspan : maximalIdeal (Germ k n) = Ideal.span (Set.range (param k n)) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal,Ideal.map_span,← Set.range_comp]
    rfl
  rw [hspan,Ideal.span_le]
  rintro _ ⟨j,rfl⟩
  obtain ⟨a,ha,hd⟩ := hs j
  let z : ImageRing f := Ideal.Quotient.mk _ a
  have hz : z ∈ RingHom.ker (imageResidue f).toRingHom := ha
  have hm : algebraMap _ (ImageLocal f) z ∈ maximalIdeal (ImageLocal f) :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff _ _).2 hz
  have hfa : f a ∈ (maximalIdeal (ImageLocal f)).map (imageLocalPull f) := by
    have hh := Ideal.mem_map_of_mem (imageLocalPull f) hm
    simpa [imageLocalPull_map,z] using hh
  rw [← hspan]
  have he : param k n j = f a + (param k n j - f a) := by ring
  rw [he]
  exact Submodule.add_mem_sup hfa hd

theorem image_dimension_exact_of_full_jet
    (hs : ∀ j : Fin n, ∃ a : A, residue k n (f a) = 0 ∧
      param k n j - f a ∈ maximalIdeal (Germ k n) ^ 2) :
    ringKrullDim (ImageRing f) = n :=
  le_antisymm (image_dimension_upper f) (image_dimension_lower_of_full_jet f hs)

end Image
end
end Brent.Paper2.RestrictedDimensions

#print axioms Brent.Paper2.RestrictedDimensions.affine_dimension_le_of_trdeg
#print axioms Brent.Paper2.RestrictedDimensions.germ_trdeg
#print axioms Brent.Paper2.RestrictedDimensions.image_dimension_exact_of_full_jet
