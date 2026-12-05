import Brent.Paper2.RestrictedOrbits.RankToPivots

/-! Comparison between the actual full ordered quotient with frozen
external coordinates, and DIMETRIX's 576-variable partial tensor ring.
At rank 552, the map to the normalized localization kills its entire
marked maximal ideal, not just the reduced point. -/
namespace Brent.Paper2.RestrictedOrbits
open Brent MvPolynomial IsLocalRing
open Brent.Paper2.Early.Helios (partialTensor patch patch_eq partial_eq_of_exact)
noncomputable section

variable {K : Type*} [Field K] {q : Table K}
variable (i : Fin 4) (p : Pivots q (Dimetrix.support i)) (hq : q.Solves)

abbrev Active := Dimetrix.restrict i q

theorem active_mem_support (s : Fin 12) : Dimetrix.active i s ∈ Dimetrix.support i := by
  rw [← Dimetrix.active_image]
  exact Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩

def activeTerm (s : Fin 12) : Dimetrix.support i :=
  ⟨Dimetrix.active i s,active_mem_support i s⟩

def smallPivots : SmallPivots (Active (q:=q) i) where
  u s := p.u (activeTerm i s)
  v s := p.v (activeTerm i s)
  u_ne s := p.u_ne (activeTerm i s)
  v_ne s := p.v_ne (activeTerm i s)

def activeVariable (x : SmallVar) : Var := (Dimetrix.active i x.1,x.2)

theorem active_coordinates {R : Type*} (d : Table R) (x : SmallVar) :
    (Dimetrix.restrict i d).coordinates x = d.coordinates (activeVariable i x) := by
  rcases x with ⟨s,m,a⟩
  cases m <;> rfl

def sliceConstants : K →+* Slice p :=
  (Ideal.Quotient.mk (fixedIdeal q (sliceFixed p))).comp C

def sliceActive : SmallTable (Slice p) :=
  Dimetrix.restrict i (universal q (sliceFixed p))

theorem sliceActive_tensor (a c e : Entry) :
    (sliceActive i p).entry a c e =
      sliceConstants i p ((Active (q:=q) i).entry a c e) := by
  let d := universal q (sliceFixed p)
  let f := sliceConstants i p
  have hpatch : patch (Dimetrix.support i) (q.map f) d = d := by
    apply patch_eq
    · intro s a hs
      exact universal_fixes q (sliceFixed p) (s,.u,a) (Or.inl hs)
    · intro s a hs
      exact universal_fixes q (sliceFixed p) (s,.v,a) (Or.inl hs)
    · intro s a hs
      exact universal_fixes q (sliceFixed p) (s,.w,a) (Or.inl hs)
  have he := partial_eq_of_exact (Dimetrix.support i) (q.map f) d
    (Decomposition.solves_map f hq) (universal_solves q (sliceFixed p))
    hpatch a c e
  change (Dimetrix.restrict i d).entry a c e = f ((Dimetrix.restrict i q).entry a c e)
  rw [Dimetrix.restrict_entry,← he,← Dimetrix.restrict_entry]
  have hm : Dimetrix.restrict i (q.map f) = (Dimetrix.restrict i q).map f := rfl
  rw [hm,Decomposition.entry_map]

/-- Actual homomorphism from the partial tensor coordinate ring to the
full normalized quotient, sending each active variable to its original
ordered coordinate and retaining the frozen external equations. -/
def sliceMap : Dimetrix.RestrictedRing (Active (q:=q) i) →+* Slice p :=
  Dimetrix.evaluateRestricted _ (sliceConstants i p) (sliceActive i p)
    (sliceActive_tensor i p hq)

@[simp] theorem sliceMap_C (c : K) :
    sliceMap i p hq (Ideal.Quotient.mk _ (C c)) = Ideal.Quotient.mk _ (C c) :=
  Dimetrix.evaluateRestricted_C _ _ _ _ c

@[simp] theorem sliceMap_X (x : SmallVar) :
    sliceMap i p hq (Ideal.Quotient.mk _ (X x)) =
      Ideal.Quotient.mk _ (X (activeVariable i x)) := by
  rw [sliceMap,Dimetrix.evaluateRestricted_X,sliceActive,active_coordinates,
    universal_coordinates]

theorem sliceMap_mark :
    (mark q (sliceFixed p) hq).comp (sliceMap i p hq) =
      Dimetrix.restrictedMark (Active (q:=q) i) := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply,sliceMap_C,mark,evaluate_C,
      Dimetrix.restrictedMark,Dimetrix.evaluateRestricted_C]
  · intro x
    simp only [RingHom.comp_apply,sliceMap_X,mark,evaluate_X,
      Dimetrix.restrictedMark,Dimetrix.evaluateRestricted_X,active_coordinates]

theorem sliceMap_local_unit
    (a : (Dimetrix.restrictedMarkIdeal (Active (q:=q) i)).primeCompl) :
    IsUnit (algebraMap (Slice p) (SliceLocal p hq) (sliceMap i p hq a.val)) := by
  have hs : sliceMap i p hq a.val ∈ (markedIdeal q (sliceFixed p) hq).primeCompl := by
    intro hz
    apply a.property
    change Dimetrix.restrictedMark (Active (q:=q) i) a.val = 0
    rw [← sliceMap_mark i p hq]
    exact hz
  exact IsLocalization.map_units _ ⟨_,hs⟩

def sliceLocalMap : Dimetrix.RestrictedLocalRing (Active (q:=q) i) →+* SliceLocal p hq :=
  IsLocalization.lift
    (M := (Dimetrix.restrictedMarkIdeal (Active (q:=q) i)).primeCompl)
    (sliceMap_local_unit i p hq)

@[simp] theorem sliceLocalMap_base
    (a : Dimetrix.RestrictedRing (Active (q:=q) i)) :
    sliceLocalMap i p hq (algebraMap _ (Dimetrix.RestrictedLocalRing (Active (q:=q) i)) a) =
      algebraMap (Slice p) (SliceLocal p hq) (sliceMap i p hq a) :=
  IsLocalization.lift_eq _ _

theorem fixed_coordinate_zero (x : Var) (hx : x ∈ sliceFixed p) :
    Ideal.Quotient.mk (fixedIdeal q (sliceFixed p)) (X x - C (q.coordinates x)) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.mem_sup_right (Ideal.subset_span ⟨⟨x,hx⟩,rfl⟩)

theorem smallPivot_fixed (j : Param) :
    activeVariable i (smallPivot (smallPivots i p) j) ∈ sliceFixed p := by
  rcases j with ⟨s,m⟩
  fin_cases m
  · exact Or.inr (Or.inl ⟨activeTerm i s,rfl⟩)
  · exact Or.inr (Or.inr ⟨activeTerm i s,rfl⟩)

theorem sliceLocalMap_pivotLift (j : Param) :
    sliceLocalMap i p hq (pivotLift (smallPivots i p) j) = 0 := by
  let x := smallPivot (smallPivots i p) j
  let c := (Active (q:=q) i).coordinates x
  change sliceLocalMap i p hq
    (algebraMap _ (Dimetrix.RestrictedLocalRing (Active (q:=q) i))
      (Ideal.Quotient.mk _ (C c⁻¹*(X x-C c)))) = 0
  rw [sliceLocalMap_base]
  simp only [map_mul,map_sub,sliceMap_X,sliceMap_C]
  have hc : c = q.coordinates (activeVariable i x) := active_coordinates i q x
  have hz := fixed_coordinate_zero i p (activeVariable i x) (smallPivot_fixed i p j)
  rw [map_sub] at hz
  rw [hc,hz, mul_zero,map_zero]

theorem restricted_maximalIdeal_killed
    (hr : 552 ≤ (Dimetrix.restrictedJacobian (Active (q:=q) i)).rank) :
    maximalIdeal (Dimetrix.RestrictedLocalRing (Active (q:=q) i)) ≤
      RingHom.ker (sliceLocalMap i p hq) := by
  rw [maximalIdeal_eq_pivot_span (smallPivots i p) hr]
  apply Ideal.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact sliceLocalMap_pivotLift i p hq j

theorem active_deviation_local_zero
    (hr : 552 ≤ (Dimetrix.restrictedJacobian (Active (q:=q) i)).rank)
    (x : SmallVar) :
    algebraMap (Slice p) (SliceLocal p hq)
      (Ideal.Quotient.mk _ (X (activeVariable i x) -
        C (q.coordinates (activeVariable i x)))) = 0 := by
  let r := Active (q:=q) i
  let a : Dimetrix.RestrictedRing r := Ideal.Quotient.mk _ (X x - C (r.coordinates x))
  have ha : a ∈ Dimetrix.restrictedMarkIdeal r := by
    change Dimetrix.restrictedMark r a = 0
    simp [a,Dimetrix.restrictedMark]
  have hm : algebraMap _ (Dimetrix.RestrictedLocalRing r) a ∈
      maximalIdeal (Dimetrix.RestrictedLocalRing r) :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff
      (Dimetrix.RestrictedLocalRing r) (Dimetrix.restrictedMarkIdeal r) a).mpr ha
  have h := restricted_maximalIdeal_killed i p hq hr hm
  change sliceLocalMap i p hq (algebraMap _ (Dimetrix.RestrictedLocalRing r) a) = 0 at h
  rw [sliceLocalMap_base] at h
  simpa only [a,map_sub,sliceMap_X,sliceMap_C,r,active_coordinates] using h

/-- Every translated original coordinate, including the 1728 external
coordinates, vanishes in the normalized local ring. -/
theorem all_deviations_local_zero
    (hr : 552 ≤ (Dimetrix.restrictedJacobian (Active (q:=q) i)).rank)
    (x : Var) :
    algebraMap (Slice p) (SliceLocal p hq)
      (Ideal.Quotient.mk _ (X x-C (q.coordinates x))) = 0 := by
  rcases x with ⟨s,m,a⟩
  by_cases hs : s ∈ Dimetrix.support i
  · rw [← Dimetrix.active_image] at hs
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hs
    exact active_deviation_local_zero i p hq hr (j,m,a)
  · rw [fixed_coordinate_zero i p (s,m,a) (Or.inl hs),map_zero]

theorem normalized_maximalIdeal_eq_bot
    (hr : 552 ≤ (Dimetrix.restrictedJacobian (Active (q:=q) i)).rank) :
    maximalIdeal (SliceLocal p hq) = ⊥ := by
  let f : MvPolynomial Var K →+* SliceLocal p hq :=
    (algebraMap (Slice p) (SliceLocal p hq)).comp
      (Ideal.Quotient.mk (fixedIdeal q (sliceFixed p)))
  have hz : RingHom.ker (MvPolynomial.eval q.coordinates) ≤ RingHom.ker f := by
    rw [ker_eval_eq_span]
    apply Ideal.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact all_deviations_local_zero i p hq hr x
  apply le_antisymm ?_ bot_le
  rw [← Localization.AtPrime.map_eq_maximalIdeal]
  apply Ideal.map_le_iff_le_comap.mpr
  intro a ha
  obtain ⟨g,rfl⟩ := Ideal.Quotient.mk_surjective a
  have hg : g ∈ RingHom.ker (MvPolynomial.eval q.coordinates) := by
    change MvPolynomial.eval q.coordinates g = 0
    exact ha
  exact Ideal.mem_bot.mpr (hz hg)

theorem slice_cotangent_zero_of_rank
    (hr : 552 ≤ (Dimetrix.restrictedJacobian (Active (q:=q) i)).rank) :
    SliceCotangentZero p hq := by
  unfold SliceCotangentZero
  rw [normalized_maximalIdeal_eq_bot i p hq hr]
  exact bot_le

/-- The actual restricted scaling orbit is an open subscheme at every
nonzero-pivot mark with the certified rank lower bound 552. -/
theorem restricted_orbit_open_of_rank
    (hr : 552 ≤ (Dimetrix.restrictedJacobian (Active (q:=q) i)).rank) :
    ∃ (t : Slice p) (ht : mark q (sliceFixed p) hq t ≠ 0)
      (e : OrbitOpenRing p t ≃+* TorusRing K (Dimetrix.support i)),
      (e.toRingHom.comp (openBase p t)).comp (pivotBase p) = orbitHom p hq :=
  scaling_orbit_open_immersion p hq (slice_cotangent_zero_of_rank i p hq hr)

end
end Brent.Paper2.RestrictedOrbits

#print axioms Brent.Paper2.RestrictedOrbits.sliceMap_mark
#print axioms Brent.Paper2.RestrictedOrbits.normalized_maximalIdeal_eq_bot
#print axioms Brent.Paper2.RestrictedOrbits.restricted_orbit_open_of_rank
