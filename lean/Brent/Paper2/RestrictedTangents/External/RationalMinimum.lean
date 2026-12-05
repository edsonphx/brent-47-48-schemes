import Brent.Paper2.RestrictedTangents.External.RationalMarkBinding
import Brent.Paper2.RestrictedTangents.External.Certificate

/-! Exact rational minimum external support at both original marked points.
The only additional numerical checks are the sixteen entries of a
four-by-four normalized chart minor at each mark. StationaryTransfer
supplies the full-column injectivity over Q from the modular witnesses.
The known space is the entire orbit plus the actual core tangent kernel
plus the LWH curve derivative, not merely a selected list of directions. -/
namespace Brent.Paper2.RestrictedTangents.External
open Brent Brent.Paper2.Early.RationalFamilies
open scoped BigOperators
noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Only two local summand scalings can affect a given coordinate. This
avoids evaluating all ninety-six terms for every pivot entry. -/
theorem ratScalePart_local (i : Fin 2) (v : Numbered Rat) (x : Fin 2304) :
    removeScalePart (markGauge i) (ratScale i) v x =
      ∑ m : Fin 2, v (gaugeCoord (markGauge i) (coordinateTerm x,m)) *
        ratScale i (coordinateTerm x,m) x := by
  classical
  simp only [removeScalePart,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (coordinateTerm x)]
  · intro s _ hs
    apply Finset.sum_eq_zero
    intro m _
    rw [ratScale_support i (s,m) x (Ne.symm hs),mul_zero]
  · simp

def rationalPivotTable (i : Fin 2) : Matrix (Fin 4) (Fin 4) Rat :=
  if i = 0 then
    !![0,0,-1/64,0; 0,1/128,-1/256,0; 1,0,1/32,0; 0,0,0,1/16]
  else
    !![0,0,-1/64,0; 0,1/2,-1/32,0; 1,0,1/256,0; 0,0,0,1/16]

theorem ratPivot_entry (i : Fin 2) (k j : Fin 4) :
    chartPivots (markGauge i) (ratScale i) (ratChart i) k j =
      rationalPivotTable i k j := by
  change ratChart i j (corePivot k) -
    removeScalePart (markGauge i) (ratScale i) (ratChart i j) (corePivot k) = _
  rw [ratScalePart_local,Fin.sum_univ_two]
  fin_cases i <;> fin_cases k <;> fin_cases j <;> decide +kernel

theorem ratPivot_binding (i : Fin 2) :
    chartPivots (markGauge i) (ratScale i) (ratChart i) =
      rationalPivotTable i := Matrix.ext (ratPivot_entry i)

theorem ratPivot_det (i : Fin 2) :
    (chartPivots (markGauge i) (ratScale i) (ratChart i)).det =
      if i = 0 then 1/131072 else 1/2048 := by
  rw [ratPivot_binding,Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.det_fin_three]
  fin_cases i <;> decide +kernel

theorem ratPivot_nonzero (i : Fin 2) :
    (chartPivots (markGauge i) (ratScale i) (ratChart i)).det ≠ 0 := by
  rw [ratPivot_det]
  fin_cases i <;> norm_num

theorem ratStationary_span (i : Fin 2) (k : Fin 4)
    (F : Finset Terms) (hF : F ∈ quartets k)
    (v : Numbered Rat) (hv : v ∈ ratKernel i) (hs : stationaryK F v) :
    v ∈ scaleSpan (ratScale i) ⊔ chartSpan (ratChart i) :=
  stationary_span_of_injectivity (ratKernel i) (markGauge i) (ratScale i)
    (ratChart i) (ratScale_mem i) (ratScale_pivot i) (ratScale_support i)
    (ratChart_tangent i) (ratChart_stationary i) (ratPivot_nonzero i) F
    ((quartet_shape k F hF).2.trans (line_external k))
    (rational_quartet_injective i k F hF) v hv hs

def stationarySubmoduleRat (F : Finset Terms) : Submodule Rat (Numbered Rat) where
  carrier := {v | stationaryK F v}
  zero_mem' := by intro x hx; rfl
  add_mem' := by
    intro v w hv hw x hx
    change v x + w x = 0
    rw [hv x hx,hw x hx,add_zero]
  smul_mem' := by
    intro a v hv x hx
    change a * v x = 0
    rw [hv x hx,mul_zero]

def ratOrbit (i : Fin 2) : Submodule Rat (Numbered Rat) :=
  (Transverse.fullOrbit (RestrictedDimensions.specialParameter i)).comap unnumberRat

def ratCore (i : Fin 2) : Submodule Rat (Numbered Rat) :=
  ratKernel i ⊓ stationarySubmoduleRat externalTerms

def ratCurve (i : Fin 2) : Numbered Rat :=
  numberRat (Transverse.curveVelocity (RestrictedDimensions.specialParameter i)).coordinates

def ratKnown (i : Fin 2) : Submodule Rat (Numbered Rat) :=
  (ratOrbit i ⊔ ratCore i) ⊔ Submodule.span Rat ({ratCurve i} : Set (Numbered Rat))

theorem ratScale_le_orbit (i : Fin 2) : scaleSpan (ratScale i) ≤ ratOrbit i := by
  apply Submodule.span_le.mpr
  rintro _ ⟨z,rfl⟩
  have he : ratScale i z = (ratGaugeValue i z)⁻¹ • ratRawScale i z := by
    funext x
    simp [ratScale,div_eq_mul_inv,mul_comm]
  rw [he]
  apply Submodule.smul_mem
  change unnumberRat (ratRawScale i z) ∈ Transverse.fullOrbit (RestrictedDimensions.specialParameter i)
  rw [ratRawScale,unnumber_number_rat]
  exact Submodule.subset_span ⟨SymmetryClassification.termIndex z.1 z.2,rfl⟩

theorem ratChart_le_core (i : Fin 2) : chartSpan (ratChart i) ≤ ratCore i := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact ⟨ratChart_tangent i j,ratChart_stationary i j⟩

theorem ratStationary_known (i : Fin 2) (k : Fin 4)
    (F : Finset Terms) (hF : F ∈ quartets k)
    (v : Numbered Rat) (hv : v ∈ ratKernel i) (hs : stationaryK F v) :
    v ∈ ratKnown i := by
  have h := ratStationary_span i k F hF v hv hs
  exact le_sup_left (show v ∈ ratOrbit i ⊔ ratCore i from
    (sup_le_sup (ratScale_le_orbit i) (ratChart_le_core i)) h)

theorem ratSupport_lower (i : Fin 2) (v : Numbered Rat)
    (hv : v ∈ ratKernel i) (hn : v ∉ ratKnown i) :
    16 ≤ (numberedSupportK v).card :=
  support_lower_of_stationary_span (ratKernel i) (ratKnown i)
    (fun w hw k F hF hs => ratStationary_known i k F hF w hw hs) v hv hn

/-- The whole core kernel lies in the span of the scalings and four chart
velocities. We use one already certified quartet; no new rank computation. -/
theorem ratCore_le_scale_chart (i : Fin 2) :
    ratCore i ≤ scaleSpan (ratScale i) ⊔ chartSpan (ratChart i) := by
  intro v hv
  let F : Finset Terms := {0,4,5,9}
  have hF : F ∈ quartets 0 := by decide +kernel
  have hs : stationaryK F v :=
    fun x hx => hv.2 x (((quartet_shape 0 F hF).2.trans (line_external 0)) hx)
  exact ratStationary_span i 0 F hF v hv.1 hs

abbrev chosenOrbit := RestrictedDimensions.Saturation.chosen

def selectedKnown (i : Fin 2) : Submodule Rat (Numbered Rat) :=
  (Submodule.span Rat (Set.range
    (Transverse.first146 (RestrictedDimensions.specialParameter i) chosenOrbit))).comap unnumberRat

theorem ratOrbit_le_selected (i : Fin 2) : ratOrbit i ≤ selectedKnown i := by
  intro v hv
  change unnumberRat v ∈ Transverse.fullOrbit (RestrictedDimensions.specialParameter i) at hv
  change unnumberRat v ∈ Submodule.span Rat (Set.range
    (Transverse.first146 (RestrictedDimensions.specialParameter i) chosenOrbit))
  rw [← Transverse.selectedOrbit_eq_fullOrbit _ _
    (RestrictedDimensions.Saturation.marked_combined_independent Rat i)] at hv
  apply (show Transverse.selectedOrbit (RestrictedDimensions.specialParameter i) chosenOrbit ≤
      Submodule.span Rat (Set.range
        (Transverse.first146 (RestrictedDimensions.specialParameter i) chosenOrbit)) from ?_) hv
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  apply Submodule.subset_span
  refine ⟨⟨j.val,by omega⟩,?_⟩
  funext x
  simp [Transverse.first146,Transverse.rows,Function.comp_def,j.isLt]

theorem ratChart_le_selected (i : Fin 2) : chartSpan (ratChart i) ≤ selectedKnown i := by
  apply Submodule.span_le.mpr
  rintro _ ⟨c,rfl⟩
  change unnumberRat (ratChart i c) ∈ Submodule.span Rat
    (Set.range (Transverse.first146 (RestrictedDimensions.specialParameter i) chosenOrbit))
  rw [ratChart,unnumber_number_rat]
  apply Submodule.subset_span
  refine ⟨⟨142+c.val,by omega⟩,?_⟩
  funext x
  have he : (⟨142+c.val-142,by omega⟩ : Fin 4) = c := by
    apply Fin.ext
    omega
  simp [Transverse.first146,Transverse.rows,he,show ¬ 142+c.val < 141 by omega,
    show 142+c.val ≠ 141 by omega,show 142+c.val < 146 by omega]

theorem ratCore_le_selected (i : Fin 2) : ratCore i ≤ selectedKnown i :=
  (ratCore_le_scale_chart i).trans
    (sup_le ((ratScale_le_orbit i).trans (ratOrbit_le_selected i)) (ratChart_le_selected i))

theorem ratCurve_le_selected (i : Fin 2) :
    Submodule.span Rat ({ratCurve i} : Set (Numbered Rat)) ≤ selectedKnown i := by
  apply Submodule.span_le.mpr
  intro v hv
  have he : v = ratCurve i := hv
  subst v
  change unnumberRat (ratCurve i) ∈ Submodule.span Rat
    (Set.range (Transverse.first146 (RestrictedDimensions.specialParameter i) chosenOrbit))
  rw [ratCurve,unnumber_number_rat]
  apply Submodule.subset_span
  refine ⟨141,?_⟩
  funext x
  simp [Transverse.first146,Transverse.rows]

theorem ratKnown_le_selected (i : Fin 2) : ratKnown i ≤ selectedKnown i :=
  sup_le (sup_le (ratOrbit_le_selected i) (ratCore_le_selected i)) (ratCurve_le_selected i)

def ratWitness (i : Fin 2) : Numbered Rat :=
  numberRat (variation (RestrictedDimensions.specialParameter i)).coordinates

theorem ratWitness_outside (i : Fin 2) : ratWitness i ∉ ratKnown i := by
  intro h
  have hs := ratKnown_le_selected i h
  change unnumberRat (ratWitness i) ∈ Submodule.span Rat
    (Set.range (Transverse.first146 (RestrictedDimensions.specialParameter i) chosenOrbit)) at hs
  rw [ratWitness,unnumber_number_rat] at hs
  exact Transverse.outside_first146 _ _
    (RestrictedDimensions.Saturation.marked_combined_independent Rat i) hs

theorem ratWitness_tangent (i : Fin 2) : ratWitness i ∈ ratKernel i := by
  apply numbered_tangent
  rw [LinearMap.mem_ker]
  funext e
  change (∑ x, (ratMark i).jacobianColumn x e.1 e.2.1 e.2.2 *
    (variation (RestrictedDimensions.specialParameter i : Rat)).coordinates x) = 0
  simp_rw [mul_comm ((ratMark i).jacobianColumn _ _ _ _)]
  rw [← Decomposition.jacobianEntry_eq_sum]
  fin_cases i
  · exact tangent_quarter e.1 e.2.1 e.2.2
  · exact tangent_two e.1 e.2.1 e.2.2

/-- Numbered support is precisely movement of a summand triple in the
original coordinates, with the designated core excluded. -/
theorem numberedSupport_rat (d : Dec Rat) :
    numberedSupportK (numberRat d.coordinates) = externalSupport d := by
  classical
  ext s
  simp only [numberedSupportK,externalSupport,Finset.mem_filter,externalTerms,
    Finset.mem_sdiff,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨hs,x,hx,hn⟩
    have he := (coordinateTerm_binding x).trans hx
    change d.coordinates ((variableNumber 48).symm x) ≠ 0 at hn
    rcases hxy : (variableNumber 48).symm x with ⟨t,m,a⟩
    rw [hxy] at he hn
    change t = s at he
    subst t
    refine ⟨hs,a,?_⟩
    cases m with
    | u => exact Or.inl hn
    | v => exact Or.inr (Or.inl hn)
    | w => exact Or.inr (Or.inr hn)
  · rintro ⟨hs,a,ha⟩
    refine ⟨hs,?_⟩
    have aux (m : Mode) (hn : d.coordinates (s,m,a) ≠ 0) :
        ∃ x : Fin 2304, coordinateTerm x = s ∧ numberRat d.coordinates x ≠ 0 := by
      refine ⟨variableNumber 48 (s,m,a),?_,?_⟩
      · rw [← coordinateTerm_binding,Equiv.symm_apply_apply]
      · change d.coordinates ((variableNumber 48).symm (variableNumber 48 (s,m,a))) ≠ 0
        rwa [Equiv.symm_apply_apply]
    rcases ha with h | h | h
    · exact aux .u h
    · exact aux .v h
    · exact aux .w h

theorem ratWitness_support (i : Fin 2) : (numberedSupportK (ratWitness i)).card = 16 := by
  rw [ratWitness,numberedSupport_rat]
  fin_cases i
  · exact support_quarter_card
  · exact support_two_card

/-- The lower bound holds for all representatives outside O + K_C + <d>,
and is attained by the original affine tangent at each rational mark. -/
theorem rational_minimum_external_support (i : Fin 2) :
    (∀ v ∈ ratKernel i, v ∉ ratKnown i → 16 ≤ (numberedSupportK v).card) ∧
      ∃ v ∈ ratKernel i, v ∉ ratKnown i ∧ (numberedSupportK v).card = 16 :=
  ⟨ratSupport_lower i,ratWitness i,ratWitness_tangent i,ratWitness_outside i,
    ratWitness_support i⟩

end
end Brent.Paper2.RestrictedTangents.External

#print axioms Brent.Paper2.RestrictedTangents.External.ratPivot_det
#print axioms Brent.Paper2.RestrictedTangents.External.ratCore_le_scale_chart
#print axioms Brent.Paper2.RestrictedTangents.External.ratWitness_outside
#print axioms Brent.Paper2.RestrictedTangents.External.rational_minimum_external_support
