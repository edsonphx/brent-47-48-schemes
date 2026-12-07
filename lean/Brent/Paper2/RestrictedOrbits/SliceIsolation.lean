import Brent.Paper2.RestrictedOrbits.ScalingAction

/-! From the actual normalized cotangent bound to a scheme-theoretic
isolated rational point. BINARY_ORBIT supplies uniform denominator clearing.
The assertion below applies to all commutative coefficient rings, so it
also rules out nilpotent or infinitesimal normalized deformations. -/
namespace Brent.Paper2.RestrictedOrbits
open Brent MvPolynomial IsLocalRing
noncomputable section

variable {K : Type*} [Field K] {q : Table K} {S : Finset Term}
variable (p : Pivots q S) (hq : q.Solves)

abbrev Slice := RestrictedRing q (sliceFixed p)
abbrev SliceLocal := MarkedLocal q (sliceFixed p) hq

/-- The precise local-ring input, not merely a bound on the dimension
of the reduced scheme. The rank proof must establish this containment
for the actual normalized slice. -/
def SliceCotangentZero : Prop :=
  maximalIdeal (SliceLocal p hq) ≤ (maximalIdeal (SliceLocal p hq)) ^ 2

theorem slice_maximalIdeal_eq_bot (h : SliceCotangentZero p hq) :
    maximalIdeal (SliceLocal p hq) = ⊥ := by
  have hh := Brent.maximalIdeal_pow_le_of_le_sup_pow_succ
    (A := SliceLocal p hq) (⊥ : Ideal (SliceLocal p hq)) 1
    (by simpa only [pow_one,bot_sup] using h)
  exact le_antisymm (by simpa only [pow_one] using hh) bot_le

/-- One denominator kills the entire marked ideal, including its
nilpotent elements. This is the actual scheme-level isolation step. -/
theorem exists_isolating_denominator (h : SliceCotangentZero p hq) :
    ∃ t : Slice p, mark q (sliceFixed p) hq t ≠ 0 ∧
      ∀ a ∈ markedIdeal q (sliceFixed p) hq, t * a = 0 := by
  let P := markedIdeal q (sliceFixed p) hq
  have hzero : ∀ a ∈ P, algebraMap (Slice p) (SliceLocal p hq) a = 0 := by
    intro a ha
    have hm := (IsLocalization.AtPrime.to_map_mem_maximal_iff
      (SliceLocal p hq) P a).mpr ha
    rw [slice_maximalIdeal_eq_bot p hq h] at hm
    exact Ideal.mem_bot.mp hm
  obtain ⟨t,ht⟩ := Brent.Paper2.BinaryOrbit.annihilate_ideal_of_local_zero
    P P hzero
  refine ⟨t.val,?_,ht⟩
  exact t.property

section CoefficientRing
variable {R : Type*} [CommRing R]

/-- Unit cancellation in arbitrary rings; no domain assumption. -/
theorem eq_zero_of_unit_mul_zero {a b : R}
    (ha : IsUnit a) (h : a * b = 0) : b = 0 := by
  obtain ⟨u,hu⟩ := ha
  rw [← hu] at h
  calc
    b = (↑u⁻¹ : R) * ((u : R) * b) := by
      rw [← mul_assoc]
      simp
    _ = 0 := by rw [h,mul_zero]

/-- Universal factorization on the isolated basic open. In particular
the result is stronger than equality on K-valued points. -/
theorem isolated_eval_eq (t : Slice p)
    (ht : ∀ a ∈ markedIdeal q (sliceFixed p) hq, t*a = 0)
    (f : K →+* R) (z : Slice p →+* R)
    (hc : ∀ c : K, z (Ideal.Quotient.mk _ (C c)) = f c)
    (hz : IsUnit (z t)) :
    z = f.comp (mark q (sliceFixed p) hq) := by
  apply RingHom.ext
  intro a
  let b : Slice p := a - Ideal.Quotient.mk _ (C (mark q (sliceFixed p) hq a))
  have hb : b ∈ markedIdeal q (sliceFixed p) hq := by
    change mark q (sliceFixed p) hq b = 0
    simp [b,mark]
  have hmul := congrArg z (ht b hb)
  rw [map_mul,map_zero] at hmul
  have he := eq_zero_of_unit_mul_zero hz hmul
  change z (a - Ideal.Quotient.mk _ (C (mark q (sliceFixed p) hq a))) = 0 at he
  rw [map_sub,hc,sub_eq_zero] at he
  exact he

theorem isolated_table_eq (t : Slice p)
    (ht : ∀ a ∈ markedIdeal q (sliceFixed p) hq, t*a = 0)
    (f : K →+* R) (d : Table R) (hd : d.Solves)
    (hf : Fixes f q (sliceFixed p) d)
    (hz : IsUnit (evaluate f q (sliceFixed p) d hd hf t)) :
    d = q.map f := by
  have he := isolated_eval_eq p hq t ht f
    (evaluate f q (sliceFixed p) d hd hf)
    (fun c => evaluate_C _ _ _ _ _ _ c) hz
  apply Brent.BinaryScheme.decomposition_ext <;> funext s a
  · have h := DFunLike.congr_fun he (Ideal.Quotient.mk _ (X (s,.u,a)))
    simpa [mark,Decomposition.map,Decomposition.coordinates] using h
  · have h := DFunLike.congr_fun he (Ideal.Quotient.mk _ (X (s,.v,a)))
    simpa [mark,Decomposition.map,Decomposition.coordinates] using h
  · have h := DFunLike.congr_fun he (Ideal.Quotient.mk _ (X (s,.w,a)))
    simpa [mark,Decomposition.map,Decomposition.coordinates] using h

theorem base_has_unit_pivots (f : K →+* R) : UnitPivots p (q.map f) := by
  intro s
  exact ⟨(baseU p f s).isUnit,(baseV p f s).isUnit⟩

/-- At every ring-valued point of the pivot-open locus whose normalized
denominator is a unit, there is a UNIQUE genuine restricted scaling.
No replacement by formal points, dominance, or tangent equality. -/
theorem unique_scaling_on_normalized_open (t : Slice p)
    (ht : ∀ a ∈ markedIdeal q (sliceFixed p) hq, t*a = 0)
    (f : K →+* R) (d : Table R) (hd : d.Solves)
    (hf : Fixes f q (external S) d) (hp : UnitPivots p d)
    (hz : IsUnit (evaluate f q (sliceFixed p) (normalize p f d hp)
      (normalize_solves p f d hp hd) (normalize_fixes p f d hp hf) t)) :
    ∃! g : Scale S R, d = act S g (q.map f) := by
  have hn := isolated_table_eq p hq t ht f (normalize p f d hp)
    (normalize_solves p f d hp hd) (normalize_fixes p f d hp hf) hz
  refine ⟨recover p f d hp,?_,?_⟩
  · rw [← hn,restore]
  · intro g hg
    apply act_injective_of_pivots p (q.map f) (base_has_unit_pivots p f)
    rw [← hg,← hn,restore]

end CoefficientRing
end
end Brent.Paper2.RestrictedOrbits

#print axioms Brent.Paper2.RestrictedOrbits.slice_maximalIdeal_eq_bot
#print axioms Brent.Paper2.RestrictedOrbits.exists_isolating_denominator
#print axioms Brent.Paper2.RestrictedOrbits.isolated_eval_eq
#print axioms Brent.Paper2.RestrictedOrbits.unique_scaling_on_normalized_open
