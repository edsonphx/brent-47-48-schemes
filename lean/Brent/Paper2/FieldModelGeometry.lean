import Brent.Paper2.IntegralPrimeModels
import Brent.Paper2.Geometry.MarkedDimensionComparison
import Brent.Paper2.GermCoordinates

/-! Compare the centered series quotient with the actual localization of
the ordered polynomial Brent algebra over a field. This generalizes the
rational comparison without depending on characteristic zero. In particular
the mod-three dimension and regularity concern the actual special-fibre
local ring, not a ring postulated to have 151 variables. -/
namespace Brent.Paper2.FieldModelGeometry
open MvPowerSeries IsLocalRing Brent.Paper2.Formal Brent.Formal

noncomputable section
variable {k : Type} [Field k]
  (q : Decomposition k Vertex Term48) (hq : q.Solves)

abbrev S := MvPowerSeries V48 k
abbrev Q := AhatAt q
abbrev L := PointLocalRing q hq

theorem ideal_le_kernel :
    idealAt q ≤ RingHom.ker (constantCoeff : S (k:=k) →+* k) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨e,rfl⟩
  exact constantCoeff_eqAt hq e

def residue : Q q →+* k :=
  Ideal.Quotient.lift (idealAt q) constantCoeff (fun _ h => ideal_le_kernel q hq h)

def constants : k →+* Q q := (Ideal.Quotient.mk (idealAt q)).comp C

theorem residue_constants (c : k) : residue q hq (constants q c) = c := by
  simp [residue, constants]

include hq in
theorem quotient_nontrivial : Nontrivial (Q q) := Function.Surjective.nontrivial
  (f := residue q hq) (fun c => ⟨constants q c,residue_constants q hq c⟩)

theorem unit_of_residue (a : Q q) (ha : residue q hq a ≠ 0) : IsUnit a := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
  have hp : constantCoeff p ≠ 0 := ha
  exact (isUnit_iff_constantCoeff.mpr (Ne.isUnit hp)).map (Ideal.Quotient.mk (idealAt q))

def poly : MvPolynomial V48 k →+* Q q :=
  (Ideal.Quotient.mk (idealAt q)).comp
    (MvPolynomial.eval₂Hom C (fun x => C (q.coordinates x) + X x))

theorem poly_equation (e : E48) :
    poly q (equation k Vertex Term48 e.1 e.2.1 e.2.2) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨e,rfl⟩)

def quotientMap : CoordinateRing k Vertex Term48 →+* Q q :=
  Ideal.Quotient.lift _ (poly q) (by
    have h : brentIdeal k Vertex Term48 ≤ RingHom.ker (poly q) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨e,rfl⟩
      exact poly_equation q e
    exact fun _ hx => h hx)

theorem residue_quotient :
    (residue q hq).comp (quotientMap q) = pointEvaluation q hq := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [residue, quotientMap, poly, pointEvaluation]
  · intro x
    simp [residue, quotientMap, poly, pointEvaluation]

theorem denominator_unit (a : (pointIdeal q hq).primeCompl) :
    IsUnit (quotientMap q a) := by
  apply unit_of_residue q hq
  rw [← RingHom.comp_apply,residue_quotient]
  exact a.2

def pull : L q hq →+* Q q :=
  IsLocalization.lift (M := (pointIdeal q hq).primeCompl)
    (denominator_unit q hq)

theorem pull_algebraMap (a : CoordinateRing k Vertex Term48) :
    pull q hq (algebraMap _ (L q hq) a) = quotientMap q a :=
  IsLocalization.lift_eq _ _

theorem pull_centered (x : V48) :
    pull q hq (GermFamily.coord q hq x) = Ideal.Quotient.mk (idealAt q) (X x) := by
  rw [GermFamily.coord,pull_algebraMap]
  simp [quotientMap,poly]

theorem pull_scalar (c : k) :
    pull q hq (algebraMap _ (L q hq)
      (Ideal.Quotient.mk (brentIdeal k Vertex Term48) (MvPolynomial.C c))) =
      constants q c := by
  rw [pull_algebraMap]
  simp [quotientMap,poly,constants]

theorem residue_pull_surjective :
    Function.Surjective ((residue q hq).comp (pull q hq)) := by
  intro c
  refine ⟨algebraMap _ (L q hq)
    (Ideal.Quotient.mk (brentIdeal k Vertex Term48) (MvPolynomial.C c)),?_⟩
  rw [RingHom.comp_apply,pull_scalar,residue_constants]

instance : IsLocalHom (pull q hq) := by
  letI : IsLocalHom ((residue q hq).comp (pull q hq)) :=
    IsLocalHom.of_surjective _ (residue_pull_surjective q hq)
  exact isLocalHom_of_comp (pull q hq) (residue q hq)

section LocalComparison
variable [Nontrivial (Q q)]

theorem maximal_le_variables :
    maximalIdeal (Q q) ≤
      Ideal.span (Set.range (fun x : V48 => Ideal.Quotient.mk (idealAt q) (X x))) := by
  intro a ha
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
  have hp : p ∈ maximalIdeal (S (k:=k)) := by
    rw [mem_maximalIdeal] at ha ⊢
    intro hu
    exact ha (hu.map (Ideal.Quotient.mk (idealAt q)))
  have h := Brent.Formal.maximalIdeal_le_span_X V48 k hp
  have hm := Ideal.mem_map_of_mem (Ideal.Quotient.mk (idealAt q)) h
  rw [Ideal.map_span,← Set.range_comp] at hm
  exact hm

theorem maximal_extension :
    (maximalIdeal (L q hq)).map (pull q hq) = maximalIdeal (Q q) := by
  apply le_antisymm
  · exact IsLocalRing.map_maximalIdeal_le (pull q hq)
  · refine (maximal_le_variables q).trans ?_
    apply Ideal.span_le.mpr
    rintro _ ⟨x,rfl⟩
    rw [← pull_centered q hq]
    exact Ideal.mem_map_of_mem _ (GermFamily.coord_mem q hq x)

theorem dimension_le : ringKrullDim (Q q) ≤ ringKrullDim (L q hq) :=
  Geometry.MarkedDimensionComparison.dim_le (pull q hq) (maximal_extension q hq)
end LocalComparison

/-- A 151-variable centered chart and the actual Jacobian rank give
regularity of the polynomial local ring in any field. -/
theorem dimension_and_regular
    (he : Nonempty (Q q ≃+* MvPowerSeries (Fin 151) k))
    (hr : Module.finrank k (Submodule.span k (Set.range
      (fun x : V48 => fun e : E48 => q.jacobianColumn x e.1 e.2.1 e.2.2))) = 2153) :
    ringKrullDim (L q hq) = 151 ∧ IsRegularLocalRing (L q hq) := by
  letI : Nontrivial (Q q) := quotient_nontrivial q hq
  obtain ⟨e⟩ := he
  have hd : ringKrullDim (Q q) = 151 := by
    rw [e.ringKrullDim,ringKrullDim_mvPowerSeries,Fintype.card_fin]
  have hl := dimension_le q hq
  rw [hd] at hl
  have hu := pointLocalDimension_le q hq
  rw [variable_count_48,hr] at hu
  refine ⟨le_antisymm (by simpa using hu) hl,?_⟩
  apply pointLocalRing_regular q hq
  rw [variable_count_48,hr]
  simpa using hl

/-! The mod-three scaled point equals the original normalized point because
16 is 1 in F3. The source uses the existing Jacobian rank certificate. -/
abbrev special := dps48Int.map (Int.castRingHom (ZMod 3))

theorem special_eq : special = dps48 (ZMod 3) := by
  have h16 : (16 : ZMod 3) = 1 := by decide
  apply Decomposition.eq_of_components <;> funext s a <;>
    simp [special,dps48,Decomposition.map,h16]

theorem special_solves : special.Solves := by
  rw [special_eq]
  exact dps48_mod3_solves

theorem actual_special_dimension_and_regular :
    ringKrullDim (PointLocalRing special special_solves) = 151 ∧
      IsRegularLocalRing (PointLocalRing special special_solves) :=
  dimension_and_regular special special_solves
    IntegralPrimeModels.actual_special_model dps48_scaled_jacobian_rank_mod3

end
end Brent.Paper2.FieldModelGeometry
