import Brent.Paper2.RestrictedTangents.External.OpenMinimum

/-! GEOMETRIX: identify the selected 146 independent rows with the
ENTIRE known space, not just a subspace of it. This strengthens the
item 21 interface and closes the reverse inclusion explicitly. -/
namespace Brent.Paper2.RestrictedTangents.External
open Brent Brent.Paper2.Early.RationalFamilies
noncomputable section

theorem first146_mem_curveKnown (i : Fin 2) (t : Rat) (hC : CurveConditions i t)
    (j : Fin 146) :
    numberRat (Transverse.first146 t chosenOrbit j) ∈ curveKnown i t := by
  by_cases h : j.val < 141
  · have hr : Transverse.first146 t chosenOrbit j =
        Orbit.coefficient (point Lwh.family t) (chosenOrbit ⟨j.val,h⟩) := by
      funext x
      simp [Transverse.first146,Transverse.rows,h]
    rw [hr]
    apply le_sup_left
    apply le_sup_left
    change unnumberRat (numberRat (Orbit.coefficient (point Lwh.family t)
      (chosenOrbit ⟨j.val,h⟩))) ∈ Transverse.fullOrbit t
    rw [unnumber_number_rat]
    exact Submodule.subset_span ⟨chosenOrbit ⟨j.val,h⟩,rfl⟩
  · by_cases hj : j.val = 141
    · have hr : Transverse.first146 t chosenOrbit j =
          (Transverse.curveVelocity t).coordinates := by
        funext x
        simp [Transverse.first146,Transverse.rows,h,hj]
      rw [hr]
      apply le_sup_right
      exact Submodule.subset_span (show curveVelocityNumbered i t ∈
        ({curveVelocityNumbered i t} : Set (Numbered Rat)) from Set.mem_singleton _)
    · let c : Fin 4 := ⟨j.val-142,by omega⟩
      have hr : Transverse.first146 t chosenOrbit j =
          (Transverse.chartVelocity c t).coordinates := by
        funext x
        simp [Transverse.first146,Transverse.rows,h,hj,j.isLt,c]
      rw [hr]
      apply le_sup_left
      apply le_sup_right
      exact ⟨curveChart_tangent i t hC.parameter_ne c,
        curveChart_stationary i t c⟩

theorem curveSelectedKnown_le_known (i : Fin 2) (t : Rat)
    (hC : CurveConditions i t) :
    curveSelectedKnown i t ≤ curveKnown i t := by
  intro v hv
  change unnumberRat v ∈ Submodule.span Rat (Set.range
    (Transverse.first146 t chosenOrbit)) at hv
  have hs : Submodule.span Rat (Set.range (Transverse.first146 t chosenOrbit)) ≤
      (curveKnown i t).comap numberRat := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact first146_mem_curveKnown i t hC j
  have h := hs hv
  change numberRat (unnumberRat v) ∈ curveKnown i t at h
  simpa only [number_unnumber_rat] using h

theorem curveKnown_eq_selected (i : Fin 2) (t : Rat) (hC : CurveConditions i t) :
    curveKnown i t = curveSelectedKnown i t :=
  le_antisymm (curveKnown_le_selected i t hC)
    (curveSelectedKnown_le_known i t hC)

/-- The numbering permutation itself gives the linear equivalence, so
the exact rank is the rank of the actual known subspace. -/
def curveKnownEquiv (i : Fin 2) (t : Rat) (hC : CurveConditions i t) :
    ↥(curveKnown i t) ≃ₗ[Rat]
      ↥(Submodule.span Rat (Set.range (Transverse.first146 t chosenOrbit))) where
  toFun v := ⟨unnumberRat v,curveKnown_le_selected i t hC v.property⟩
  invFun v := ⟨numberRat v,curveSelectedKnown_le_known i t hC (by
    change unnumberRat (numberRat (v : RatV → Rat)) ∈ _
    simpa only [unnumber_number_rat] using v.property)⟩
  left_inv v := Subtype.ext (number_unnumber_rat v)
  right_inv v := Subtype.ext (unnumber_number_rat v)
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

theorem genericKnown_rank_of_conditions (i : Fin 2) (t : Rat)
    (hC : CurveConditions i t) :
    Module.finrank Rat (genericKnown t) = 146 := by
  rw [← curveKnown_eq_generic i t]
  exact (curveKnownEquiv i t hC).finrank_eq.trans
    (Transverse.rank146 t chosenOrbit hC.combined_independent)

theorem marked_actual_known_rank (i : Fin 2) :
    Module.finrank Rat (genericKnown (RestrictedDimensions.specialParameter i)) = 146 := by
  obtain ⟨P,hP,hgood⟩ := curve_conditions_open i
  exact genericKnown_rank_of_conditions i _ (hgood _ hP)

/-- One principal open at each mark supplies the actual known-space rank,
all five additional independent rows beyond the orbit, and the exact
minimum-support witness. No additional rank certificates are evaluated. -/
theorem marked_open_rank_and_minimum (i : Fin 2) :
    ∃ P : Polynomial Rat, P.eval (RestrictedDimensions.specialParameter i) ≠ 0 ∧
      ∀ t : Rat, P.eval t ≠ 0 →
        Module.finrank Rat (Transverse.fullOrbit t) = 141 ∧
        Module.finrank Rat (genericKnown t) = 146 ∧
        GenericMinimum t := by
  obtain ⟨P,hP,hgood⟩ := curve_conditions_open i
  refine ⟨P,hP,?_⟩
  intro t ht
  have hC := hgood t ht
  exact ⟨Transverse.fullOrbit_rank t chosenOrbit hC.combined_independent,
    genericKnown_rank_of_conditions i t hC,generic_minimum_of_conditions i t hC⟩

end
end Brent.Paper2.RestrictedTangents.External

#print axioms Brent.Paper2.RestrictedTangents.External.curveKnown_eq_selected
#print axioms Brent.Paper2.RestrictedTangents.External.marked_actual_known_rank
#print axioms Brent.Paper2.RestrictedTangents.External.marked_open_rank_and_minimum
