import Brent.Paper2.RestrictedDimensions.Saturation.FullImage
import Brent.Paper2.RestrictedDimensions.Saturation.DerivativeRank
import Brent.Paper2.RestrictedDimensions.ExactRestricted

/-! Item 7: exact Krull dimension of the actual orbit-saturated
two-parameter surfaces. Both bounds concern the prime image quotient;
the full-group chart is identified with its normalized 143-coordinate
chart, while the independent differential provides a local algebraic
lower bound. Neither conclusion is an equality of tangent dimensions. -/
namespace Brent.Paper2.RestrictedDimensions.Saturation
open Brent Brent.Paper2.Early.RationalFamilies Brent.Paper2.GermFamily
open MvPolynomial IsLocalRing TrivSqZeroExt
open scoped BigOperators
noncomputable section

variable (K : Type) [Field K] {n : Nat}

theorem residue_zero_mem (a : Germ K n) (ha : residue K n a = 0) :
    a ∈ maximalIdeal (Germ K n) := by
  rw [mem_maximalIdeal,mem_nonunits_iff]
  intro hu
  exact (hu.map (residue K n)).ne_zero ha

/-- The actual coordinate pullback has full first-order rank, so all
parameter classes are pulled back from centered polynomial functions
on the image. This is the concrete hypothesis of the previously
proved local Krull-dimension theorem. -/
theorem image_full_jet (p : Dec (Germ K n))
    (hi : LinearIndependent K (derivative p).row) (j : Fin n) :
    ∃ a : AmbientPolynomial K, residue K n (imagePull K p a) = 0 ∧
      param K n j - imagePull K p a ∈ maximalIdeal (Germ K n) ^ 2 := by
  classical
  have hr : (derivative p).rank = n := by
    rw [Matrix.rank_eq_finrank_span_row,finrank_span_eq_card hi,Fintype.card_fin]
  have hs : Function.Surjective (derivative p).mulVecLin := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]
    exact hr
  obtain ⟨a,ha⟩ := hs (Pi.single j 1)
  let centered (x : V) : AmbientPolynomial K :=
    X x - C (residue K n (p.coordinates x))
  let q : AmbientPolynomial K := ∑ x : V, C (a x) * centered x
  let f := imagePull K p
  have hc (x : V) : f (centered x) =
      p.coordinates x - algebraMap K (Germ K n) (residue K n (p.coordinates x)) := by
    simp [f,imagePull,centered]
  have hres (x : V) : residue K n (f (centered x)) = 0 := by
    rw [hc,map_sub,residue_algebraMap_k,sub_self]
  have hq : residue K n (f q) = 0 := by
    simp [q,map_sum,map_mul,hres]
  refine ⟨q,hq,?_⟩
  apply mem_sq_of_germJet
  · exact residue_zero_mem K _ (by rw [map_sub,residue_param,hq,sub_zero])
  · intro i
    have hai : ∑ x : V, derivative p i x * a x =
        (Pi.single j (1 : K) : Fin n → K) i := by
      have h := congrFun ha i
      simpa only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct] using h
    have hcoord (x : V) : (germJet K n i (f (centered x))).snd =
        derivative p i x := by
      rw [hc,map_sub,TrivSqZeroExt.snd_sub,germJet_algebraMap_k]
      simp [derivative,TrivSqZeroExt.algebraMap_eq_inl]
    have hterm (x : V) : (germJet K n i (f (C (a x) * centered x))).snd =
        derivative p i x * a x := by
      rw [map_mul,map_mul]
      have hconst : f (C (a x)) = algebraMap K (Germ K n) (a x) := by
        simp [f,imagePull]
      rw [hconst,germJet_algebraMap_k,TrivSqZeroExt.algebraMap_eq_inl,
        DualNumber.snd_mul,TrivSqZeroExt.fst_inl,TrivSqZeroExt.snd_inl,
        zero_mul,add_zero,hcoord,mul_comm]
    rw [map_sub,TrivSqZeroExt.snd_sub,germJet_param]
    change (if j = i then DualNumber.eps else (0 : DualNumber K)).snd -
      (germJet K n i (f q)).snd = 0
    unfold q
    rw [map_sum,map_sum,TrivSqZeroExt.snd_sum]
    simp only [hterm,hai]
    by_cases h : j=i
    · subst i
      simp
    · simp [h,Ne.symm h]

theorem image_dimension_exact_of_independent (p : Dec (Germ K n))
    (hi : LinearIndependent K (derivative p).row) :
    ringKrullDim (ImageRing (imagePull K p)) = n :=
  image_dimension_exact_of_full_jet _ (image_full_jet K p hi)

section Publication
variable [CharZero K]

/-- All four genuine orbit-saturated surfaces have dimension 143. -/
theorem saturation_dimension_exact (i : Fin 2) (c : Fin 4) :
    ringKrullDim (SaturationRing K c (specialParameter (K:=K) i)
      (specialParameter_ne i)) = 143 := by
  change ringKrullDim (AmbientPolynomial K ⧸
    RingHom.ker (fullPull K c (specialParameter (K:=K) i)
      (specialParameter_ne i)).toRingHom) = 143
  rw [image_kernel_eq K c _ _]
  exact image_dimension_exact_of_independent K _
    (marked_derivative_independent K i c)

/-- The marked localization of the prime image quotient has the same
exact dimension. The closed point is the original LWH mark. -/
theorem saturation_local_dimension_exact (i : Fin 2) (c : Fin 4) :
    ringKrullDim (SaturationLocal K c (specialParameter (K:=K) i)
      (specialParameter_ne i)) = 143 := by
  rw [saturation_local_global,saturation_dimension_exact]

theorem saturation_prime (i : Fin 2) (c : Fin 4) :
    (RingHom.ker (fullPull K c (specialParameter (K:=K) i)
      (specialParameter_ne i)).toRingHom).IsPrime := RingHom.ker_isPrime _

theorem saturation_mark (i : Fin 2) (c : Fin 4) (x : V) :
    residue K 146 (fullPull K c (specialParameter (K:=K) i)
      (specialParameter_ne i) (X x)) = (marked (K:=K) i).coordinates x := by
  have he := congrArg (fun p : Dec K => p.coordinates x)
    (chartFamily_residue K fullSlot 144 145 c (specialParameter (K:=K) i)
      (specialParameter_ne i))
  have hx : residue K 146 ((fullFamily K c (specialParameter (K:=K) i)
      (specialParameter_ne i)).coordinates x) = (marked (K:=K) i).coordinates x := by
    rcases x with ⟨s,m,a⟩
    cases m <;> exact he
  simpa [fullPull,imagePull] using hx

/-- Publication-facing conjunction: the actual restricted local
scheme is regular of dimension 25, and the actual saturated affine
image is prime, of dimension 143 globally and at the marked point. -/
theorem item7 (i : Fin 2) (c : Fin 4) :
    ringKrullDim (RestrictedLocalRing (restrictedPoint (K:=K) i c)) = 25 ∧
    IsRegularLocalRing (RestrictedLocalRing (restrictedPoint (K:=K) i c)) ∧
    (RingHom.ker (fullPull K c (specialParameter (K:=K) i)
      (specialParameter_ne i)).toRingHom).IsPrime ∧
    ringKrullDim (SaturationRing K c (specialParameter (K:=K) i)
      (specialParameter_ne i)) = 143 ∧
    ringKrullDim (SaturationLocal K c (specialParameter (K:=K) i)
      (specialParameter_ne i)) = 143 :=
  ⟨special_restricted_dimension_exact i c,special_restricted_regular i c,
    saturation_prime K i c,saturation_dimension_exact K i c,
    saturation_local_dimension_exact K i c⟩

end Publication
end
end Brent.Paper2.RestrictedDimensions.Saturation

#print axioms Brent.Paper2.RestrictedDimensions.Saturation.image_full_jet
#print axioms Brent.Paper2.RestrictedDimensions.Saturation.saturation_dimension_exact
#print axioms Brent.Paper2.RestrictedDimensions.Saturation.saturation_local_dimension_exact
#print axioms Brent.Paper2.RestrictedDimensions.Saturation.saturation_mark
#print axioms Brent.Paper2.RestrictedDimensions.Saturation.item7
