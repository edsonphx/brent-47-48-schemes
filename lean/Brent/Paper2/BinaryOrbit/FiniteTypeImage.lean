import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import Mathlib.Tactic

/-! The finite-type image step for the actual orbit. This uses Chevalley
on prime spectra, and separately proves the algebraically closed
field-valued point lifting statement. A dense formal germ alone is not
used as an assertion of Zariski openness. -/
namespace Brent.Paper2.BinaryOrbit
open Topology PrimeSpectrum
noncomputable section

section Constructible

variable {X : Type*} [TopologicalSpace X]

/-- A constructible condition is constant near the chosen point,
when restricted to the closure of that point. -/
theorem constructible_constant_on_specializations (S : Set X)
    (hS : IsConstructible S) (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U ∩ closure ({x} : Set X), (y ∈ S ↔ x ∈ S) := by
  induction hS using IsConstructible.empty_union_induction with
  | open_retrocompact V hV _ =>
    by_cases hx : x ∈ V
    · exact ⟨V,hV,hx,fun y hy => ⟨fun _ => hx,fun _ => hy.1⟩⟩
    · refine ⟨Set.univ,isOpen_univ,Set.mem_univ x,?_⟩
      intro y hy
      have hc : closure ({x} : Set X) ⊆ Vᶜ :=
        closure_minimal (Set.singleton_subset_iff.mpr hx) hV.isClosed_compl
      have hy' : y ∉ V := hc hy.2
      exact ⟨fun h => (hy' h).elim,fun h => (hx h).elim⟩
  | union S hS T hT hs ht =>
    obtain ⟨U,hU,hx,hu⟩ := hs
    obtain ⟨V,hV,hx',hv⟩ := ht
    refine ⟨U ∩ V,hU.inter hV,⟨hx,hx'⟩,?_⟩
    intro y hy
    change (y ∈ S ∨ y ∈ T) ↔ (x ∈ S ∨ x ∈ T)
    rw [hu y ⟨hy.1.1,hy.2⟩,hv y ⟨hy.1.2,hy.2⟩]
  | compl S hS hs =>
    obtain ⟨U,hU,hx,hu⟩ := hs
    refine ⟨U,hU,hx,?_⟩
    intro y hy
    exact not_congr (hu y hy)

end Constructible

section Denominators
variable {A : Type*} [CommRing A] [IsNoetherianRing A]
variable (P : Ideal A) [P.IsPrime]

private theorem annihilate_finset (s : Finset A)
    (h : ∀ a ∈ s, algebraMap A (Localization.AtPrime P) a = 0) :
    ∃ t : P.primeCompl, ∀ a ∈ s, (t : A)*a = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨t,ht⟩ := ih (fun b hb => h b (Finset.mem_insert_of_mem hb))
    obtain ⟨v,hv⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl (Localization.AtPrime P) a).mp
      (h a (Finset.mem_insert_self _ _))
    refine ⟨t*v,?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · change (t : A)*(v : A)*a = 0
      rw [mul_assoc,hv,mul_zero]
    · change (t : A)*(v : A)*b = 0
      rw [mul_right_comm,ht b hb,zero_mul]

/-- Uniformly clear all denominators of a finitely generated ideal
whose image in the actual localization is zero. -/
theorem annihilate_ideal_of_local_zero (I : Ideal A)
    (h : ∀ a ∈ I, algebraMap A (Localization.AtPrime P) a = 0) :
    ∃ t : P.primeCompl, ∀ a ∈ I, (t : A)*a = 0 := by
  classical
  obtain ⟨s,hs⟩ := IsNoetherian.noetherian I
  have he : Ideal.span (↑s : Set A) = I := hs
  obtain ⟨t,ht⟩ := annihilate_finset P s
    (fun a ha => h a (he ▸ Ideal.subset_span ha))
  refine ⟨t,?_⟩
  intro a ha
  rw [← he] at ha
  induction ha using Submodule.span_induction with
  | mem x hx => exact ht x hx
  | zero => exact mul_zero _
  | add x y _ _ hx hy => rw [mul_add,hx,hy,add_zero]
  | smul c x _ hx =>
    change (t : A)*(c*x) = 0
    rw [← mul_assoc,mul_comm (t : A) c,mul_assoc,hx,mul_zero]

end Denominators

section Image
variable {A B : Type*} [CommRing A] [CommRing B]
    [IsNoetherianRing A] [IsDomain B]
variable (phi : A →+* B) (P : Ideal A) [P.IsPrime]

/-- If the kernel of a finite-presentation map to a domain dies at P,
its image on spectra contains a nonempty basic open of the whole
target, not just a relatively open subset of a formal component. -/
theorem exists_basicOpen_in_image
    (hfp : phi.FinitePresentation)
    (hle : RingHom.ker phi ≤ P)
    (hzero : ∀ a ∈ RingHom.ker phi, algebraMap A (Localization.AtPrime P) a = 0) :
    ∃ t : A, phi t ≠ 0 ∧
      (basicOpen t : Set (PrimeSpectrum A)) ⊆ Set.range (comap phi) := by
  let x : PrimeSpectrum A := ⟨RingHom.ker phi,RingHom.ker_isPrime phi⟩
  have hx : x ∈ Set.range (comap phi) := by
    refine ⟨⟨⊥,Ideal.bot_prime⟩,?_⟩
    apply PrimeSpectrum.ext
    rfl
  have hc := isConstructible_range_comap hfp
  obtain ⟨U,hU,hxU,hU'⟩ :=
    constructible_constant_on_specializations _ hc x
  obtain ⟨V,⟨b,rfl⟩,hxb,hbU⟩ :=
    isTopologicalBasis_basic_opens.isOpen_iff.mp hU x hxU
  obtain ⟨s,hs⟩ := annihilate_ideal_of_local_zero P (RingHom.ker phi) hzero
  have hs' : phi (s : A) ≠ 0 := fun hz => s.property (hle hz)
  have hb' : phi b ≠ 0 := hxb
  refine ⟨(s : A)*b,by rw [map_mul]; exact mul_ne_zero hs' hb',?_⟩
  intro y hy
  have hys : y ∈ basicOpen (s : A) :=
    basicOpen_mul_le_left _ _ hy
  have hyb : y ∈ basicOpen b :=
    basicOpen_mul_le_right _ _ hy
  have hycl : y ∈ closure ({x} : Set (PrimeSpectrum A)) := by
    rw [closure_singleton,mem_zeroLocus]
    intro a ha
    have hz : (s : A)*a ∈ y.asIdeal := by rw [hs a ha]; exact Ideal.zero_mem _
    exact (y.isPrime.mem_or_mem hz).resolve_left hys
  exact (hU' y ⟨hbU hyb,hycl⟩).mpr hx

end Image

section ClosedField
variable {K A B : Type*} [Field K] [IsAlgClosed K]
  [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
  [Algebra.FiniteType K B]

/-- Zariski's lemma followed by algebraic closedness, with the actual
quotient map through a specified maximal ideal. -/
def algHom_at_maximal (m : Ideal B) [m.IsMaximal] : B →ₐ[K] K := by
  letI := Ideal.Quotient.field m
  letI : Module.Finite K (B ⧸ m) :=
    finite_of_finite_type_of_isJacobsonRing K (B ⧸ m)
  let g : B ⧸ m →ₐ[K] K := IsAlgClosed.lift
  exact g.comp (Ideal.Quotient.mkₐ K m)

theorem algHom_at_maximal_zero (m : Ideal B) [m.IsMaximal] (b : B)
    (hb : b ∈ m) : algHom_at_maximal (K:=K) m b = 0 := by
  change _ (Ideal.Quotient.mk m b) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb,map_zero]

/-- A K-valued point in the scheme-theoretic image has a K-valued lift.
No assumption that an arbitrary prime point already has residue K. -/
theorem lift_closed_point (phi : A →ₐ[K] B) (y : A →ₐ[K] K)
    (hy : (⟨RingHom.ker y.toRingHom,RingHom.ker_isPrime y.toRingHom⟩ :
      PrimeSpectrum A) ∈ Set.range (comap phi.toRingHom)) :
    ∃ z : B →ₐ[K] K, z.comp phi = y := by
  obtain ⟨q,hq⟩ := hy
  obtain ⟨m,hm,hqm⟩ := Ideal.exists_le_maximal q.asIdeal q.isPrime.ne_top
  letI : m.IsMaximal := hm
  let z : B →ₐ[K] K := algHom_at_maximal m
  refine ⟨z,?_⟩
  apply AlgHom.ext
  intro a
  let b := a - algebraMap K A (y a)
  have hb : b ∈ RingHom.ker y.toRingHom := by
    change y b = 0
    simp [b]
  have hphi : phi b ∈ q.asIdeal := by
    have he := congrArg PrimeSpectrum.asIdeal hq
    change Ideal.comap phi.toRingHom q.asIdeal = RingHom.ker y.toRingHom at he
    change b ∈ Ideal.comap phi.toRingHom q.asIdeal
    rw [he]
    exact hb
  have hz : z (phi b) = 0 := algHom_at_maximal_zero m _ (hqm hphi)
  change z (phi a - phi (algebraMap K A (y a))) = 0 at hz
  simpa only [map_sub,AlgHom.commutes,Algebra.algebraMap_self, RingHom.id_apply,
    sub_eq_zero] using hz

/-- A nonzero element of a finite-type domain over an algebraically
closed field survives at some rational point. -/
theorem exists_closed_point_avoiding [IsDomain B] (b : B) (hb : b ≠ 0) :
    ∃ z : B →ₐ[K] K, z b ≠ 0 := by
  let L := Localization.Away b
  letI : IsDomain L :=
    IsLocalization.isDomain_of_le_nonZeroDivisors L
      (powers_le_nonZeroDivisors_of_noZeroDivisors hb)
  obtain ⟨m,hm⟩ := Ideal.exists_maximal L
  letI : m.IsMaximal := hm
  let z : L →ₐ[K] K := algHom_at_maximal m
  refine ⟨z.comp (IsScalarTower.toAlgHom K B L),?_⟩
  have hu : IsUnit (algebraMap B L b) :=
    IsLocalization.map_units L ⟨b,Submonoid.mem_powers _⟩
  exact (hu.map z).ne_zero

end ClosedField
end
end Brent.Paper2.BinaryOrbit
