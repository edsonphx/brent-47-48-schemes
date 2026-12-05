import Brent.Paper2.RestrictedDimensions.EmbeddingDimension
import Brent.Paper2.GermFamily

/-! An exact family in the original fixed partial-tensor fibre yields
a local homomorphism to an affine parameter germ. The dimension comparison
uses actual maximal ideals and Nakayama, not tangent dimension alone.
Adapted from GermFamily.lower_of_independent. -/
namespace Brent.Paper2.RestrictedDimensions
open Brent.Paper2.GermFamily MvPolynomial IsLocalRing
open scoped BigOperators
noncomputable section

variable {k : Type} [Field k] {n : Nat}
variable (p : Decomposition k (Fin 4) (Fin 12))

def restrictedCoord (x : RestrictedVariable) : RestrictedLocalRing p :=
  algebraMap _ (RestrictedLocalRing p)
    (Ideal.Quotient.mk (restrictedIdeal p) (X x - C (p.coordinates x)))

theorem restrictedCoord_mem (x : RestrictedVariable) :
    restrictedCoord p x ∈ maximalIdeal (RestrictedLocalRing p) := by
  rw [restrictedCoord, IsLocalization.AtPrime.to_map_mem_maximal_iff
    (RestrictedLocalRing p) (restrictedMarkIdeal p)]
  change restrictedMark p _ = 0
  unfold restrictedMark
  rw [map_sub, evaluateRestricted_X, evaluateRestricted_C]
  simp

variable (d : Decomposition (Germ k n) (Fin 4) (Fin 12))
variable (hd : ∀ a b c, d.entry a b c = algebraMap k (Germ k n) (p.entry a b c))
variable (hbase : ∀ x, residue k n (d.coordinates x) = p.coordinates x)

def restrictedPullQuot : RestrictedRing p →+* Germ k n :=
  evaluateRestricted p (algebraMap k (Germ k n)) d hd

include hbase in
theorem restricted_residue_pullQuot :
    (residue k n).comp (restrictedPullQuot p d hd) = restrictedMark p := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [restrictedPullQuot,restrictedMark,evaluateRestricted,residue_algebraMap_k]
  · intro x
    simp [restrictedPullQuot,restrictedMark,evaluateRestricted,hbase]

include hbase in
theorem restrictedPullQuot_unit (z : (restrictedMarkIdeal p).primeCompl) : IsUnit (restrictedPullQuot p d hd z) := by
  apply isUnit_of_residue_ne_zero k n
  rw [← RingHom.comp_apply,restricted_residue_pullQuot p d hd hbase]
  exact z.2

noncomputable def restrictedPull : RestrictedLocalRing p →+* Germ k n :=
  IsLocalization.lift (M := (restrictedMarkIdeal p).primeCompl)
    (restrictedPullQuot_unit p d hd hbase)

theorem restrictedPull_algebraMap (z : RestrictedRing p) :
    restrictedPull p d hd hbase (algebraMap _ (RestrictedLocalRing p) z) = restrictedPullQuot p d hd z :=
  IsLocalization.lift_eq _ _

theorem restrictedPull_mem {a : RestrictedLocalRing p} (ha : a ∈ maximalIdeal (RestrictedLocalRing p)) :
    restrictedPull p d hd hbase a ∈ maximalIdeal (Germ k n) := by
  obtain ⟨⟨z,s⟩,rfl⟩ := IsLocalization.mk'_surjective (restrictedMarkIdeal p).primeCompl a
  dsimp only at ha ⊢
  have hz : z ∈ restrictedMarkIdeal p := by
    rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff (RestrictedLocalRing p) (restrictedMarkIdeal p),
      ← IsLocalization.mk'_spec (RestrictedLocalRing p) z s]
    exact Ideal.mul_mem_right _ _ ha
  have hspec := congrArg (restrictedPull p d hd hbase)
    (IsLocalization.mk'_spec (RestrictedLocalRing p) z s)
  rw [map_mul,restrictedPull_algebraMap,restrictedPull_algebraMap] at hspec
  have hres := congrArg (residue k n) hspec
  rw [map_mul,← RingHom.comp_apply (residue k n) (restrictedPullQuot p d hd),
    ← RingHom.comp_apply (residue k n) (restrictedPullQuot p d hd),
    restricted_residue_pullQuot p d hd hbase] at hres
  have hz0 : restrictedMark p z = 0 := hz
  have hs0 : restrictedMark p s ≠ 0 := s.2
  rw [hz0] at hres
  have hz' : residue k n (restrictedPull p d hd hbase (IsLocalization.mk' (RestrictedLocalRing p) z s)) = 0 :=
    (mul_eq_zero.mp hres).resolve_right hs0
  rw [mem_maximalIdeal,mem_nonunits_iff]
  intro hu
  exact (hu.map (residue k n)).ne_zero hz'

instance restrictedPull_isLocalHom : IsLocalHom (restrictedPull p d hd hbase) where
  map_nonunit a ha := by
    by_contra hna
    exact (mem_maximalIdeal _).mp (restrictedPull_mem p d hd hbase ((mem_maximalIdeal _).mpr hna)) ha

theorem restrictedJet_pull_coord (j : Fin n) (x : RestrictedVariable) :
    (germJet k n j (restrictedPull p d hd hbase (restrictedCoord p x))).snd =
      (germJet k n j (d.coordinates x)).snd := by
  rw [restrictedCoord,restrictedPull_algebraMap]
  simp only [restrictedPullQuot,evaluateRestricted,Ideal.Quotient.lift_mk,map_sub,eval₂Hom_X',eval₂Hom_C]
  rw [TrivSqZeroExt.snd_sub,germJet_algebraMap_k]
  simp [TrivSqZeroExt.algebraMap_eq_inl]

noncomputable def restrictedDerivative : Matrix (Fin n) (RestrictedVariable) k :=
  fun j x => (germJet k n j (d.coordinates x)).snd

include hd hbase in
/-- Exact families of full differential rank give a local dimension lower bound.
This is an algebraic local-ring statement, valid also over finite fields. -/
theorem restricted_lower_of_independent
    (hli : LinearIndependent k (restrictedDerivative d).row) :
    (n : WithBot ℕ∞) ≤ ringKrullDim (RestrictedLocalRing p) := by
  classical
  have hrank : (restrictedDerivative d).rank = n := by
    rw [Matrix.rank_eq_finrank_span_row,finrank_span_eq_card hli,Fintype.card_fin]
  have hsurj : Function.Surjective (restrictedDerivative d).mulVecLin := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]
    exact hrank
  suffices key : ringKrullDim (Germ k n) ≤ ringKrullDim (RestrictedLocalRing p) by
    exact (le_ringKrullDim_affineGerm k n).trans key
  refine ringKrullDim_le_of_maximalIdeal_le
    (A := RestrictedLocalRing p) (B := Germ k n) (restrictedPull p d hd hbase) ?_
  have hmB : maximalIdeal (Germ k n) = Ideal.span (Set.range (param k n)) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal,Ideal.map_span,← Set.range_comp]
    rfl
  refine hmB.le.trans ?_
  rw [Ideal.span_le]
  rintro _ ⟨j,rfl⟩
  obtain ⟨a,ha⟩ := hsurj (Pi.single j 1)
  let y := restrictedCoord p
  let f := restrictedPull p d hd hbase
  let comb : Germ k n := ∑ l, algebraMap k (Germ k n) (a l) * f (y l)
  have hcomb : comb ∈ (maximalIdeal (RestrictedLocalRing p)).map f := by
    refine Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ ?_)
    exact restrictedCoord_mem p _
  have hdiff : param k n j - comb ∈ maximalIdeal (Germ k n) ^ 2 := by
    apply mem_sq_of_germJet
    · refine Ideal.sub_mem _ (hmB ▸ Ideal.subset_span ⟨j,rfl⟩) ?_
      exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (restrictedPull_mem p d hd hbase (restrictedCoord_mem p _))
    · intro i
      have hai : ∑ l, restrictedDerivative d i l * a l = (Pi.single j (1 : k) : Fin n → k) i := by
        have h := congrFun ha i
        simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct] at h
        exact h
      have hterm : ∀ l, (germJet k n i (algebraMap k (Germ k n) (a l) * f (y l))).snd =
          restrictedDerivative d i l * a l := by
        intro l
        rw [map_mul,germJet_algebraMap_k,TrivSqZeroExt.algebraMap_eq_inl,
          DualNumber.snd_mul,TrivSqZeroExt.fst_inl,TrivSqZeroExt.snd_inl,zero_mul,add_zero,
          restrictedJet_pull_coord,mul_comm]
        rfl
      rw [map_sub,TrivSqZeroExt.snd_sub,germJet_param,map_sum,TrivSqZeroExt.snd_sum]
      simp only [hterm]
      rw [hai]
      by_cases h : j = i
      · subst h; simp
      · simp [h,Ne.symm h]
  have hsum : param k n j = comb + (param k n j - comb) := by ring
  rw [SetLike.mem_coe,hsum]
  exact Submodule.add_mem_sup hcomb hdiff


end
end Brent.Paper2.RestrictedDimensions

#print axioms Brent.Paper2.RestrictedDimensions.restricted_residue_pullQuot
#print axioms Brent.Paper2.RestrictedDimensions.restrictedPull_isLocalHom
#print axioms Brent.Paper2.RestrictedDimensions.restricted_lower_of_independent
