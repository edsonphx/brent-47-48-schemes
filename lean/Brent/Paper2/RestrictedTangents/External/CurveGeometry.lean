import Brent.Paper2.RestrictedTangents.External.OpenQuartets

/-! Parameter-uniform source geometry for the minimum-support argument.
All finite-rank premises will be supplied by polynomial persistence in
OpenMinimum. These lemmas do not require another numerical rank replay. -/
namespace Brent.Paper2.RestrictedTangents.External
open Brent Brent.Paper2.Early.RationalFamilies Brent.Paper2.GermFamily
open scoped BigOperators
noncomputable section

def curvePoint (t : Rat) : Dec Rat := point Lwh.family t

theorem curveNumbered_tangent (t : Rat) (v : RatV → Rat)
    (hv : v ∈ LinearMap.ker (differential (curvePoint t))) :
    numberRat v ∈ curveKernel t := by
  change differential (curvePoint t) (unnumberRat (numberRat v)) = 0
  rw [unnumber_number_rat]
  exact LinearMap.mem_ker.mp hv

def curveRawScale (i : Fin 2) (t : Rat) (z : ScalingIndex) : Numbered Rat :=
  numberRat (Orbit.coefficient (curvePoint t) (SymmetryClassification.termIndex z.1 z.2))

def curveGaugeValue (i : Fin 2) (t : Rat) (z : ScalingIndex) : Rat :=
  (curvePoint t).coordinates ((variableNumber 48).symm (gaugeCoord (markGauge i) z))

def curveScale (i : Fin 2) (t : Rat) (z : ScalingIndex) : Numbered Rat :=
  fun x => curveRawScale i t z x / curveGaugeValue i t z

theorem curveRawScale_gauge (i : Fin 2) (t : Rat) (z z' : ScalingIndex) :
    curveRawScale i t z (gaugeCoord (markGauge i) z') =
      if z=z' then curveGaugeValue i t z' else 0 := by
  rcases z with ⟨s,m⟩
  rcases z' with ⟨s',n⟩
  have hlt : ¬ (SymmetryClassification.termIndex s m).val < 48 := by
    change ¬ 48+2*s.val+m.val < 48
    omega
  fin_cases m <;> fin_cases n <;> by_cases h : s=s' <;>
    simp [curveRawScale,curveGaugeValue,numberRat,gaugeCoord,Orbit.coefficient,
      hlt,term_scalar,h,Decomposition.coordinates]

theorem curveScale_pivot (i : Fin 2) (t : Rat) (hg : ∀ z, curveGaugeValue i t z ≠ 0) (z z' : ScalingIndex) :
    curveScale i t z (gaugeCoord (markGauge i) z') = if z=z' then 1 else 0 := by
  rw [curveScale,curveRawScale_gauge]
  by_cases h : z=z'
  · subst z'
    simp [hg]
  · simp [h]

theorem curveScale_mem (i : Fin 2) (t : Rat) (hd : eval t Lwh.family.den ≠ 0) (z : ScalingIndex) :
    curveScale i t z ∈ curveKernel t := by
  have h := curveNumbered_tangent t _
    (BinaryScheme.coefficient_mem_tangent (curvePoint t) (Lwh.solves t hd)
      (SymmetryClassification.termIndex z.1 z.2))
  change curveRawScale i t z ∈ curveKernel t at h
  have he : curveScale i t z = (curveGaugeValue i t z)⁻¹ • curveRawScale i t z := by
    funext x
    simp [curveScale,div_eq_mul_inv,mul_comm]
  rw [he]
  exact Submodule.smul_mem _ _ h

theorem curveScale_support (i : Fin 2) (t : Rat) (z : ScalingIndex) (x : Fin 2304)
    (hx : coordinateTerm x ≠ z.1) : curveScale i t z x = 0 := by
  rcases z with ⟨s,m⟩
  rw [← coordinateTerm_binding] at hx
  rcases he : (variableNumber 48).symm x with ⟨s',n,a,b⟩
  simp only [he] at hx
  have hlt : ¬ (SymmetryClassification.termIndex s m).val < 48 := by
    change ¬ 48+2*s.val+m.val < 48
    omega
  cases n <;>
    simp [curveScale,curveRawScale,numberRat,he,Orbit.coefficient,hlt,term_scalar,Ne.symm hx]

def curveChart (i : Fin 2) (t : Rat) (c : Fin 4) : Numbered Rat :=
  numberRat (Transverse.chartVelocity c t).coordinates

theorem curveChart_stationary (i : Fin 2) (t : Rat) (c : Fin 4) :
    stationaryK externalTerms (curveChart i t c) := by
  intro x hx
  rw [← coordinateTerm_binding] at hx
  rcases he : (variableNumber 48).symm x with ⟨s,m,a⟩
  simp only [he] at hx
  have hsub : RestrictedDimensions.support c ⊆ core := by
    fin_cases c <;> decide +kernel
  have hn : s ∉ RestrictedDimensions.support c := fun h => (Finset.mem_sdiff.mp hx).2 (hsub h)
  change (Transverse.chartVelocity c t).coordinates
    ((variableNumber 48).symm x) = 0
  rw [he,RestrictedDimensions.Saturation.chartVelocity_binding]
  cases m <;> simp [Transverse.transportVelocity,Transverse.zeroPoint,patch,hn,Decomposition.coordinates]

theorem curveChart_tangent (i : Fin 2) (t : Rat) (ht : t ≠ 0) (c : Fin 4) :
    curveChart i t c ∈ curveKernel t := by
  let P := RestrictedDimensions.Saturation.normalizedFamily Rat c t ht
  let f := germJet Rat 143 RestrictedDimensions.Saturation.hIndex
  let q := P.map f
  have hsol : P.Solves :=
    RestrictedDimensions.Saturation.chartFamily_solves Rat RestrictedDimensions.Saturation.normSlot
      RestrictedDimensions.Saturation.tIndex RestrictedDimensions.Saturation.hIndex c t ht
  have hres : P.map (residue Rat 143) = curvePoint t :=
    RestrictedDimensions.Saturation.chartFamily_residue Rat RestrictedDimensions.Saturation.normSlot
      RestrictedDimensions.Saturation.tIndex RestrictedDimensions.Saturation.hIndex c t ht
  have hbase : q.constantPart = curvePoint t := by
    calc
      q.constantPart = P.map (residue Rat 143) := by
        apply point_eq <;> intro s a <;>
          exact RestrictedDimensions.Saturation.germJet_fst Rat _ _
      _ = curvePoint t := hres
  have hq : q.Solves := Decomposition.solves_map f hsol
  have hder : q.tangentPart.coordinates =
      (Transverse.chartVelocity c t).coordinates := by
    funext x
    exact RestrictedDimensions.Saturation.normalized_h_derivative Rat c t ht x
  apply curveNumbered_tangent
  change (Transverse.chartVelocity c t).coordinates ∈ LinearMap.ker
    (differential (curvePoint t))
  rw [← hder,LinearMap.mem_ker]
  funext e
  change (∑ x, (curvePoint t).jacobianColumn x e.1 e.2.1 e.2.2 *
    q.tangentPart.coordinates x) = 0
  simp_rw [mul_comm ((curvePoint t).jacobianColumn _ _ _ _)]
  rw [← Decomposition.jacobianEntry_eq_sum,← hbase]
  exact q.tangent_satisfies_differential hq e.1 e.2.1 e.2.2

def curveOrbit (i : Fin 2) (t : Rat) : Submodule Rat (Numbered Rat) :=
  (Transverse.fullOrbit t).comap unnumberRat

def curveCore (i : Fin 2) (t : Rat) : Submodule Rat (Numbered Rat) :=
  curveKernel t ⊓ stationarySubmoduleRat externalTerms

def curveVelocityNumbered (i : Fin 2) (t : Rat) : Numbered Rat :=
  numberRat (Transverse.curveVelocity t).coordinates

def curveKnown (i : Fin 2) (t : Rat) : Submodule Rat (Numbered Rat) :=
  (curveOrbit i t ⊔ curveCore i t) ⊔ Submodule.span Rat ({curveVelocityNumbered i t} : Set (Numbered Rat))

theorem curveScale_le_orbit (i : Fin 2) (t : Rat) : scaleSpan (curveScale i t) ≤ curveOrbit i t := by
  apply Submodule.span_le.mpr
  rintro _ ⟨z,rfl⟩
  have he : curveScale i t z = (curveGaugeValue i t z)⁻¹ • curveRawScale i t z := by
    funext x
    simp [curveScale,div_eq_mul_inv,mul_comm]
  rw [he]
  apply Submodule.smul_mem
  change unnumberRat (curveRawScale i t z) ∈ Transverse.fullOrbit t
  rw [curveRawScale,unnumber_number_rat]
  exact Submodule.subset_span ⟨SymmetryClassification.termIndex z.1 z.2,rfl⟩

theorem curveChart_le_core (i : Fin 2) (t : Rat) (ht : t ≠ 0) : chartSpan (curveChart i t) ≤ curveCore i t := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact ⟨curveChart_tangent i t ht j,curveChart_stationary i t j⟩

/-- Every finite-dimensional premise is stated at the actual curve parameter. -/
structure CurveConditions (i : Fin 2) (t : Rat) : Prop where
  parameter_ne : t ≠ 0
  denominator_ne : eval t Lwh.family.den ≠ 0
  gauge_ne : ∀ z, curveGaugeValue i t z ≠ 0
  pivot_ne : (chartPivots (markGauge i) (curveScale i t) (curveChart i t)).det ≠ 0
  combined_independent : LinearIndependent Rat (Transverse.rows t chosenOrbit)
  injective : ∀ (k : Fin 4) (F : Finset Terms), F ∈ quartets k →
    ∀ v ∈ curveKernel t, (∀ x, constrained (markGauge i) F x → v x = 0) → v = 0

theorem curveStationary_span (i : Fin 2) (t : Rat) (h : CurveConditions i t)
    (k : Fin 4) (F : Finset Terms) (hF : F ∈ quartets k)
    (v : Numbered Rat) (hv : v ∈ curveKernel t) (hs : stationaryK F v) :
    v ∈ scaleSpan (curveScale i t) ⊔ chartSpan (curveChart i t) :=
  stationary_span_of_injectivity (curveKernel t) (markGauge i) (curveScale i t)
    (curveChart i t) (curveScale_mem i t h.denominator_ne) (curveScale_pivot i t h.gauge_ne)
    (curveScale_support i t) (curveChart_tangent i t h.parameter_ne)
    (curveChart_stationary i t) h.pivot_ne F
    ((quartet_shape k F hF).2.trans (line_external k))
    (h.injective k F hF) v hv hs

theorem curveStationary_known (i : Fin 2) (t : Rat) (hC : CurveConditions i t) (k : Fin 4)
    (F : Finset Terms) (hF : F ∈ quartets k)
    (v : Numbered Rat) (hv : v ∈ curveKernel t) (hs : stationaryK F v) :
    v ∈ curveKnown i t := by
  have h := curveStationary_span i t hC k F hF v hv hs
  exact le_sup_left (show v ∈ curveOrbit i t ⊔ curveCore i t from
    (sup_le_sup (curveScale_le_orbit i t) (curveChart_le_core i t hC.parameter_ne)) h)

theorem curveSupport_lower (i : Fin 2) (t : Rat) (hC : CurveConditions i t) (v : Numbered Rat)
    (hv : v ∈ curveKernel t) (hn : v ∉ curveKnown i t) :
    16 ≤ (numberedSupportK v).card :=
  support_lower_of_stationary_span (curveKernel t) (curveKnown i t)
    (fun w hw k F hF hs => curveStationary_known i t hC k F hF w hw hs) v hv hn

theorem curveCore_le_scale_chart (i : Fin 2) (t : Rat) (hC : CurveConditions i t) :
    curveCore i t ≤ scaleSpan (curveScale i t) ⊔ chartSpan (curveChart i t) := by
  intro v hv
  let F : Finset Terms := {0,4,5,9}
  have hF : F ∈ quartets 0 := by decide +kernel
  have hs : stationaryK F v :=
    fun x hx => hv.2 x (((quartet_shape 0 F hF).2.trans (line_external 0)) hx)
  exact curveStationary_span i t hC 0 F hF v hv.1 hs

def curveSelectedKnown (i : Fin 2) (t : Rat) : Submodule Rat (Numbered Rat) :=
  (Submodule.span Rat (Set.range
    (Transverse.first146 t chosenOrbit))).comap unnumberRat

theorem curveOrbit_le_selected (i : Fin 2) (t : Rat) (hC : CurveConditions i t) : curveOrbit i t ≤ curveSelectedKnown i t := by
  intro v hv
  change unnumberRat v ∈ Transverse.fullOrbit t at hv
  change unnumberRat v ∈ Submodule.span Rat (Set.range
    (Transverse.first146 t chosenOrbit))
  rw [← Transverse.selectedOrbit_eq_fullOrbit _ _
    hC.combined_independent] at hv
  apply (show Transverse.selectedOrbit t chosenOrbit ≤
      Submodule.span Rat (Set.range
        (Transverse.first146 t chosenOrbit)) from ?_) hv
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  apply Submodule.subset_span
  refine ⟨⟨j.val,by omega⟩,?_⟩
  funext x
  simp [Transverse.first146,Transverse.rows,Function.comp_def,j.isLt]

theorem curveChart_le_selected (i : Fin 2) (t : Rat) : chartSpan (curveChart i t) ≤ curveSelectedKnown i t := by
  apply Submodule.span_le.mpr
  rintro _ ⟨c,rfl⟩
  change unnumberRat (curveChart i t c) ∈ Submodule.span Rat
    (Set.range (Transverse.first146 t chosenOrbit))
  rw [curveChart,unnumber_number_rat]
  apply Submodule.subset_span
  refine ⟨⟨142+c.val,by omega⟩,?_⟩
  funext x
  have he : (⟨142+c.val-142,by omega⟩ : Fin 4) = c := by
    apply Fin.ext
    omega
  simp [Transverse.first146,Transverse.rows,he,show ¬ 142+c.val < 141 by omega,
    show 142+c.val ≠ 141 by omega,show 142+c.val < 146 by omega]

theorem curveCore_le_selected (i : Fin 2) (t : Rat) (hC : CurveConditions i t) : curveCore i t ≤ curveSelectedKnown i t :=
  (curveCore_le_scale_chart i t hC).trans
    (sup_le ((curveScale_le_orbit i t).trans (curveOrbit_le_selected i t hC)) (curveChart_le_selected i t))

theorem curveVelocityNumbered_le_selected (i : Fin 2) (t : Rat) :
    Submodule.span Rat ({curveVelocityNumbered i t} : Set (Numbered Rat)) ≤ curveSelectedKnown i t := by
  apply Submodule.span_le.mpr
  intro v hv
  have he : v = curveVelocityNumbered i t := hv
  subst v
  change unnumberRat (curveVelocityNumbered i t) ∈ Submodule.span Rat
    (Set.range (Transverse.first146 t chosenOrbit))
  rw [curveVelocityNumbered,unnumber_number_rat]
  apply Submodule.subset_span
  refine ⟨141,?_⟩
  funext x
  simp [Transverse.first146,Transverse.rows]

theorem curveKnown_le_selected (i : Fin 2) (t : Rat) (hC : CurveConditions i t) : curveKnown i t ≤ curveSelectedKnown i t :=
  sup_le (sup_le (curveOrbit_le_selected i t hC) (curveCore_le_selected i t hC)) (curveVelocityNumbered_le_selected i t)

def curveWitness (i : Fin 2) (t : Rat) : Numbered Rat :=
  numberRat (variation t).coordinates

theorem curveWitness_outside (i : Fin 2) (t : Rat) (hC : CurveConditions i t) : curveWitness i t ∉ curveKnown i t := by
  intro h
  have hs := curveKnown_le_selected i t hC h
  change unnumberRat (curveWitness i t) ∈ Submodule.span Rat
    (Set.range (Transverse.first146 t chosenOrbit)) at hs
  rw [curveWitness,unnumber_number_rat] at hs
  exact Transverse.outside_first146 _ _
    hC.combined_independent hs

theorem curveWitness_tangent (i : Fin 2) (t : Rat)
    (hd : eval t Lwh.family.den ≠ 0) : curveWitness i t ∈ curveKernel t := by
  apply curveNumbered_tangent
  rw [LinearMap.mem_ker]
  funext e
  change (∑ x, (curvePoint t).jacobianColumn x e.1 e.2.1 e.2.2 *
    (variation t).coordinates x) = 0
  simp_rw [mul_comm ((curvePoint t).jacobianColumn _ _ _ _)]
  rw [← Decomposition.jacobianEntry_eq_sum]
  exact tangent_all t hd e.1 e.2.1 e.2.2

theorem curveWitness_support (i : Fin 2) (t : Rat) (hC : CurveConditions i t) :
    (numberedSupportK (curveWitness i t)).card = 16 := by
  apply le_antisymm
  · rw [curveWitness,numberedSupport_rat,← active_card]
    exact Finset.card_le_card (support_subset t)
  · exact curveSupport_lower i t hC _ (curveWitness_tangent i t hC.denominator_ne)
      (curveWitness_outside i t hC)

theorem curve_minimum_external_support (i : Fin 2) (t : Rat) (hC : CurveConditions i t) :
    (∀ v ∈ curveKernel t, v ∉ curveKnown i t → 16 ≤ (numberedSupportK v).card) ∧
      ∃ v ∈ curveKernel t, v ∉ curveKnown i t ∧ (numberedSupportK v).card = 16 :=
  ⟨curveSupport_lower i t hC,curveWitness i t,curveWitness_tangent i t hC.denominator_ne,
    curveWitness_outside i t hC,curveWitness_support i t hC⟩

end
end Brent.Paper2.RestrictedTangents.External

#print axioms Brent.Paper2.RestrictedTangents.External.curve_minimum_external_support
