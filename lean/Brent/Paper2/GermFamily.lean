import Brent.AffineGerm
import Brent.Paper2.Data
import Brent.EmbeddingDimension
import Brent.FamilyTangents
import Mathlib.LinearAlgebra.Matrix.Rank

open MvPolynomial IsLocalRing
open scoped BigOperators

namespace Brent.Paper2.GermFamily

section Parameters
variable (k : Type) [Field k] (n : Nat)

/-- The germ of the n-dimensional parameter space. -/
abbrev Germ := AffineGerm k n

noncomputable def param (i : Fin n) : Germ k n :=
  algebraMap (MvPolynomial (Fin n) k) (Germ k n) (X i)

/-- Evaluation at the origin of the parameter space. -/
noncomputable def residue : Germ k n →+* k :=
  IsLocalization.lift (M := (idealOfVars (Fin n) k).primeCompl) (g := constantCoeff) fun g =>
    isUnit_iff_ne_zero.mpr fun h => g.2 ((mem_idealOfVars_iff k n g).mpr h)

theorem residue_algebraMap (g : MvPolynomial (Fin n) k) :
    residue k n (algebraMap _ (Germ k n) g) = constantCoeff g :=
  IsLocalization.lift_eq _ _

theorem algebraMap_germ (c : k) :
    algebraMap k (Germ k n) c = algebraMap (MvPolynomial (Fin n) k) (Germ k n) (C c) := by
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin n) k) (Germ k n), algebraMap_eq]

@[simp] theorem residue_param (i : Fin n) : residue k n (param k n i) = 0 := by
  simp [param, residue_algebraMap]

@[simp] theorem residue_algebraMap_k (c : k) : residue k n (algebraMap k (Germ k n) c) = c := by
  rw [algebraMap_germ, residue_algebraMap, constantCoeff_C]

theorem residue_eq_zero_of_mem {b : Germ k n} (hb : b ∈ maximalIdeal (Germ k n)) :
    residue k n b = 0 := by
  have hle : maximalIdeal (Germ k n) ≤ RingHom.ker (residue k n) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
    intro g hg
    rw [Ideal.mem_comap, RingHom.mem_ker, residue_algebraMap]
    exact (mem_idealOfVars_iff k n g).mp hg
  exact hle hb

theorem isUnit_of_residue_ne_zero {b : Germ k n} (h : residue k n b ≠ 0) : IsUnit b := by
  by_contra hu
  exact h (residue_eq_zero_of_mem k n ((mem_maximalIdeal _).mpr hu))

theorem param_mem (i : Fin n) : param k n i ∈ maximalIdeal (Germ k n) := by
  rw [param, IsLocalization.AtPrime.to_map_mem_maximal_iff (Germ k n) (idealOfVars (Fin n) k)]
  exact Ideal.subset_span ⟨i, rfl⟩

theorem germJet_param (i j : Fin n) :
    germJet k n j (param k n i) = if i = j then DualNumber.eps else 0 := by
  simp [param, germJet_algebraMap, axisJet]

theorem germJet_algebraMap_k (j : Fin n) (c : k) :
    germJet k n j (algebraMap k (Germ k n) c) = algebraMap k (DualNumber k) c := by
  rw [algebraMap_germ, germJet_algebraMap]
  simp [axisJet]

section GermMatrix

variable {α : Type} [Fintype α] [DecidableEq α]

/-- `1 + Σᵢ tᵢ Eᵢ` over the parameter germ. -/
noncomputable def germMatrix (E : Fin n → Matrix α α k) : Matrix α α (Germ k n) :=
  1 + ∑ i, param k n i • (E i).map (algebraMap k (Germ k n))

theorem germMatrix_apply (E : Fin n → Matrix α α k) (a b : α) :
    germMatrix k n E a b = (1 : Matrix α α (Germ k n)) a b +
      ∑ i, param k n i * algebraMap k (Germ k n) (E i a b) := by
  simp [germMatrix, Matrix.sum_apply]

theorem map_residue_germMatrix (E : Fin n → Matrix α α k) :
    (germMatrix k n E).map (residue k n) = 1 := by
  ext a b
  rw [Matrix.map_apply, germMatrix_apply, map_add, map_sum]
  simp [Matrix.one_apply, apply_ite (residue k n)]

theorem isUnit_germMatrix (E : Fin n → Matrix α α k) : IsUnit (germMatrix k n E) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  apply isUnit_of_residue_ne_zero
  rw [RingHom.map_det, RingHom.mapMatrix_apply, map_residue_germMatrix, Matrix.det_one]
  exact one_ne_zero

theorem germJet_germMatrix (E : Fin n → Matrix α α k) (j : Fin n) (a b : α) :
    germJet k n j (germMatrix k n E a b) = ⟨(1 : Matrix α α k) a b, E j a b⟩ := by
  rw [germMatrix_apply, map_add, map_sum]
  simp only [map_mul, germJet_param, germJet_algebraMap_k, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  apply TrivSqZeroExt.ext
  · by_cases h : a = b <;> simp [Matrix.one_apply, h, TrivSqZeroExt.algebraMap_eq_inl]
  · by_cases h : a = b <;> simp [Matrix.one_apply, h, TrivSqZeroExt.algebraMap_eq_inl]

/-- `1 + Σᵢ tᵢ eᵢ` over the parameter germ. -/
noncomputable def germScalar (e : Fin n → k) : Germ k n :=
  1 + ∑ i, param k n i * algebraMap k (Germ k n) (e i)

theorem residue_germScalar (e : Fin n → k) : residue k n (germScalar k n e) = 1 := by
  simp [germScalar, map_sum]

theorem isUnit_germScalar (e : Fin n → k) : IsUnit (germScalar k n e) :=
  isUnit_of_residue_ne_zero k n (by rw [residue_germScalar]; exact one_ne_zero)

theorem germJet_germScalar (e : Fin n → k) (j : Fin n) :
    germJet k n j (germScalar k n e) = ⟨1, e j⟩ := by
  rw [germScalar, map_add, map_sum]
  simp only [map_mul, germJet_param, germJet_algebraMap_k, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, map_one]
  apply TrivSqZeroExt.ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]

end GermMatrix


end Parameters

section GeneralFamily

variable {k : Type} [Field k] {n r : Nat}
variable (p : Decomposition k Vertex (Fin r)) (hp : p.Solves)
variable (d : Decomposition (Germ k n) Vertex (Fin r)) (hd : d.Solves)
variable (hbase : ∀ x, residue k n (d.coordinates x) = p.coordinates x)

/-- Pullback of polynomial functions along an actual exact family. -/
noncomputable def pullPoly : MvPolynomial (Variable Vertex (Fin r)) k →+* Germ k n :=
  eval₂Hom (algebraMap k (Germ k n)) d.coordinates

include hd in
theorem pullPoly_equation (a b c : Vertex × Vertex) :
    pullPoly d (equation k Vertex (Fin r) a b c) = 0 := by
  have hs := hd a b c
  simp only [pullPoly,equation,map_sub,map_sum,map_mul,eval₂Hom_X',eval₂Hom_C]
  rw [sub_eq_zero]
  simp only [Decomposition.entry] at hs
  convert hs using 1
  simp [matrixMultiplicationEntry,apply_ite (algebraMap k (Germ k n))]

noncomputable def pullQuot : CoordinateRing k Vertex (Fin r) →+* Germ k n :=
  Ideal.Quotient.lift _ (pullPoly d) <| by
    intro f hf
    have hle : brentIdeal k Vertex (Fin r) ≤ RingHom.ker (pullPoly d) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨⟨a,b,c⟩,rfl⟩
      exact pullPoly_equation d hd a b c
    exact hle hf

include hbase in
theorem residue_pullQuot : (residue k n).comp (pullQuot d hd) = pointEvaluation p hp := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [pullQuot,pullPoly,pointEvaluation]
  · intro x
    simp only [RingHom.comp_apply,pullQuot,Ideal.Quotient.lift_mk,pullPoly,eval₂Hom_X']
    rw [hbase]
    simp [pointEvaluation]

include hbase in
theorem pullQuot_unit (z : (pointIdeal p hp).primeCompl) : IsUnit (pullQuot d hd z) := by
  apply isUnit_of_residue_ne_zero k n
  rw [← RingHom.comp_apply,residue_pullQuot p hp d hd hbase]
  exact z.2

noncomputable def pull : PointLocalRing p hp →+* Germ k n :=
  IsLocalization.lift (M := (pointIdeal p hp).primeCompl)
    (pullQuot_unit p hp d hd hbase)

theorem pull_algebraMap (z : CoordinateRing k Vertex (Fin r)) :
    pull p hp d hd hbase (algebraMap _ (PointLocalRing p hp) z) = pullQuot d hd z :=
  IsLocalization.lift_eq _ _

theorem pull_mem {a : PointLocalRing p hp} (ha : a ∈ maximalIdeal (PointLocalRing p hp)) :
    pull p hp d hd hbase a ∈ maximalIdeal (Germ k n) := by
  obtain ⟨⟨z,s⟩,rfl⟩ := IsLocalization.mk'_surjective (pointIdeal p hp).primeCompl a
  dsimp only at ha ⊢
  have hz : z ∈ pointIdeal p hp := by
    rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff (PointLocalRing p hp) (pointIdeal p hp),
      ← IsLocalization.mk'_spec (PointLocalRing p hp) z s]
    exact Ideal.mul_mem_right _ _ ha
  have hspec := congrArg (pull p hp d hd hbase)
    (IsLocalization.mk'_spec (PointLocalRing p hp) z s)
  rw [map_mul,pull_algebraMap,pull_algebraMap] at hspec
  have hres := congrArg (residue k n) hspec
  rw [map_mul,← RingHom.comp_apply (residue k n) (pullQuot d hd),
    ← RingHom.comp_apply (residue k n) (pullQuot d hd),
    residue_pullQuot p hp d hd hbase] at hres
  have hz0 : pointEvaluation p hp z = 0 := hz
  have hs0 : pointEvaluation p hp s ≠ 0 := s.2
  rw [hz0] at hres
  have hz' : residue k n (pull p hp d hd hbase (IsLocalization.mk' (PointLocalRing p hp) z s)) = 0 :=
    (mul_eq_zero.mp hres).resolve_right hs0
  rw [mem_maximalIdeal,mem_nonunits_iff]
  intro hu
  exact (hu.map (residue k n)).ne_zero hz'

instance pull_isLocalHom : IsLocalHom (pull p hp d hd hbase) where
  map_nonunit a ha := by
    by_contra hna
    exact (mem_maximalIdeal _).mp (pull_mem p hp d hd hbase ((mem_maximalIdeal _).mpr hna)) ha

noncomputable def coord (x : Variable Vertex (Fin r)) : PointLocalRing p hp :=
  algebraMap _ (PointLocalRing p hp)
    (Ideal.Quotient.mk (brentIdeal k Vertex (Fin r)) (X x - C (p.coordinates x)))

theorem coord_mem (x : Variable Vertex (Fin r)) :
    coord p hp x ∈ maximalIdeal (PointLocalRing p hp) := by
  rw [coord,IsLocalization.AtPrime.to_map_mem_maximal_iff (PointLocalRing p hp) (pointIdeal p hp)]
  change pointEvaluation p hp _ = 0
  simp [pointEvaluation]

theorem germJet_pull_coord (j : Fin n) (x : Variable Vertex (Fin r)) :
    (germJet k n j (pull p hp d hd hbase (coord p hp x))).snd =
      (germJet k n j (d.coordinates x)).snd := by
  rw [coord,pull_algebraMap]
  simp only [pullQuot,Ideal.Quotient.lift_mk,pullPoly,map_sub,eval₂Hom_X',eval₂Hom_C]
  rw [TrivSqZeroExt.snd_sub,germJet_algebraMap_k]
  simp [TrivSqZeroExt.algebraMap_eq_inl]

noncomputable def derivative : Matrix (Fin n) (Variable Vertex (Fin r)) k :=
  fun j x => (germJet k n j (d.coordinates x)).snd

include hd hbase in
/-- Exact families of full differential rank give a local dimension lower bound.
This is an algebraic local-ring statement, valid also over finite fields. -/
theorem lower_of_independent
    (hli : LinearIndependent k (derivative d).row) :
    (n : WithBot ℕ∞) ≤ ringKrullDim (PointLocalRing p hp) := by
  classical
  have hrank : (derivative d).rank = n := by
    rw [Matrix.rank_eq_finrank_span_row,finrank_span_eq_card hli,Fintype.card_fin]
  have hsurj : Function.Surjective (derivative d).mulVecLin := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]
    exact hrank
  suffices key : ringKrullDim (Germ k n) ≤ ringKrullDim (PointLocalRing p hp) by
    exact (le_ringKrullDim_affineGerm k n).trans key
  refine ringKrullDim_le_of_maximalIdeal_le
    (A := PointLocalRing p hp) (B := Germ k n) (pull p hp d hd hbase) ?_
  have hmB : maximalIdeal (Germ k n) = Ideal.span (Set.range (param k n)) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal,Ideal.map_span,← Set.range_comp]
    rfl
  refine hmB.le.trans ?_
  rw [Ideal.span_le]
  rintro _ ⟨j,rfl⟩
  obtain ⟨a,ha⟩ := hsurj (Pi.single j 1)
  let y := coord p hp
  let f := pull p hp d hd hbase
  let comb : Germ k n := ∑ l, algebraMap k (Germ k n) (a l) * f (y l)
  have hcomb : comb ∈ (maximalIdeal (PointLocalRing p hp)).map f := by
    refine Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ ?_)
    exact coord_mem p hp _
  have hdiff : param k n j - comb ∈ maximalIdeal (Germ k n) ^ 2 := by
    apply mem_sq_of_germJet
    · refine Ideal.sub_mem _ (hmB ▸ Ideal.subset_span ⟨j,rfl⟩) ?_
      exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (pull_mem p hp d hd hbase (coord_mem p hp _))
    · intro i
      have hai : ∑ l, derivative d i l * a l = (Pi.single j (1 : k) : Fin n → k) i := by
        have h := congrFun ha i
        simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct] at h
        exact h
      have hterm : ∀ l, (germJet k n i (algebraMap k (Germ k n) (a l) * f (y l))).snd =
          derivative d i l * a l := by
        intro l
        rw [map_mul,germJet_algebraMap_k,TrivSqZeroExt.algebraMap_eq_inl,
          DualNumber.snd_mul,TrivSqZeroExt.fst_inl,TrivSqZeroExt.snd_inl,zero_mul,add_zero,
          germJet_pull_coord,mul_comm]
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

end GeneralFamily
end Brent.Paper2.GermFamily
