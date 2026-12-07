import Brent.Paper2.RestrictedTangents.External.OpenGeometry

/-! GEOMETRIX: item 9, generic minimum external support along the original
LWH curve, by the original stationary-quartet certificates and actual
gauge, chart-pivot and combined 147-row minor persistence. -/
namespace Brent.Paper2.RestrictedTangents.External
open Brent Brent.Paper2.Early.RationalFamilies
open OpenRegular
open scoped BigOperators
noncomputable section

set_option maxHeartbeats 0

theorem curve_conditions_open (i : Fin 2) :
    ∃ P : Polynomial Rat, P.eval (RestrictedDimensions.specialParameter i) ≠ 0 ∧
      ∀ t : Rat, P.eval t ≠ 0 → CurveConditions i t := by
  obtain ⟨G,hG,gaugeGood⟩ := reg_nonzero_all
    (fun z : ScalingIndex => fun t => curveGaugeValue i t z)
    (reg_gauge i) (marked_gauge_ne i)
  obtain ⟨B,hB,pivotGood⟩ := reg_nonzero (reg_chart_pivot_det i)
    (marked_chart_pivot_ne i)
  obtain ⟨R,hR,rankGood⟩ := reg_nonzero (reg_combined_det i)
    (marked_combined_det_ne i)
  obtain ⟨D,hD,denGood⟩ := reg_nonzero
    (reg_eval (RestrictedDimensions.specialParameter i : Rat) Lwh.family.den)
    (mark_lwh_den_ne i)
  obtain ⟨Q,hQ,_,quartetGood⟩ := stationary_quartets_open i
  let P : Polynomial Rat := Polynomial.X * D * G * B * R * Q
  have hmark : P.eval (RestrictedDimensions.specialParameter i) ≠ 0 := by
    simp only [P,Polynomial.eval_mul,Polynomial.eval_X]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (RestrictedDimensions.specialParameter_ne i) hD) hG) hB) hR) hQ
  refine ⟨P,hmark,?_⟩
  intro t ht
  have ht0 : t ≠ 0 := by
    intro hz
    apply ht
    simp only [P,Polynomial.eval_mul,Polynomial.eval_X,hz,zero_mul]
  have hd : D.eval t ≠ 0 := by
    intro hz
    apply ht
    simp only [P,Polynomial.eval_mul,hz,mul_zero,zero_mul]
  have hg : G.eval t ≠ 0 := by
    intro hz
    apply ht
    simp only [P,Polynomial.eval_mul,hz,mul_zero,zero_mul]
  have hb : B.eval t ≠ 0 := by
    intro hz
    apply ht
    simp only [P,Polynomial.eval_mul,hz,mul_zero,zero_mul]
  have hr : R.eval t ≠ 0 := by
    intro hz
    apply ht
    simp only [P,Polynomial.eval_mul,hz,mul_zero,zero_mul]
  have hq : Q.eval t ≠ 0 := by
    intro hz
    apply ht
    simp only [P,Polynomial.eval_mul,hz,mul_zero]
  have hden := denGood t hd
  refine ⟨ht0,hden,gaugeGood t hg,pivotGood t hb,?_,?_⟩
  · exact Transverse.source_independent t chosenOrbit (markColumns i) (rankGood t hr)
  · exact quartetGood t hq hden

/-- The entire connected-symmetry differential, the entire core-supported
Brent kernel and the LWH curve tangent, independently of auxiliary gauge. -/
def genericKnown (t : Rat) : Submodule Rat (Numbered Rat) :=
  ((Transverse.fullOrbit t).comap unnumberRat ⊔
    (curveKernel t ⊓ stationarySubmoduleRat externalTerms)) ⊔
      Submodule.span Rat
        ({numberRat (Transverse.curveVelocity t).coordinates} : Set (Numbered Rat))

theorem curveKnown_eq_generic (i : Fin 2) (t : Rat) :
    curveKnown i t = genericKnown t := rfl

/-- The original external variation, not an arbitrary replacement vector. -/
def genericWitness (t : Rat) : Numbered Rat :=
  numberRat (variation t).coordinates

def GenericMinimum (t : Rat) : Prop :=
  (∀ v ∈ curveKernel t, v ∉ genericKnown t → 16 ≤ (numberedSupportK v).card) ∧
    genericWitness t ∈ curveKernel t ∧
    genericWitness t ∉ genericKnown t ∧
    (numberedSupportK (genericWitness t)).card = 16

theorem generic_minimum_of_conditions (i : Fin 2) (t : Rat)
    (h : CurveConditions i t) : GenericMinimum t := by
  refine ⟨?_,?_,?_,?_⟩
  · intro v hv hn
    apply curveSupport_lower i t h v hv
    rw [curveKnown_eq_generic]
    exact hn
  · exact curveWitness_tangent i t h.denominator_ne
  · simpa only [curveWitness,genericWitness,curveKnown_eq_generic] using
      curveWitness_outside i t h
  · exact curveWitness_support i t h

/-- The sum of squares realizes the union of the two marked opens
on rational points. All conclusions concern the same actual LWH point,
known space and source-bound witness, regardless of marked gauge. -/
theorem rational_open_minimum_external_support :
    ∃ P : Polynomial Rat,
      P.eval (1/4 : Rat) ≠ 0 ∧ P.eval (2 : Rat) ≠ 0 ∧
      {t : Rat | P.eval t = 0}.Finite ∧
      ∀ t : Rat, P.eval t ≠ 0 →
        t ≠ 0 ∧ eval t Lwh.family.den ≠ 0 ∧ (curvePoint t).Solves ∧
        GenericMinimum t := by
  obtain ⟨P0,h0,H0⟩ := curve_conditions_open (0 : Fin 2)
  obtain ⟨P1,h1,H1⟩ := curve_conditions_open (1 : Fin 2)
  change P0.eval (1/4 : Rat) ≠ 0 at h0
  change P1.eval (2 : Rat) ≠ 0 at h1
  let P : Polynomial Rat := P0^2 + P1^2
  have he (t : Rat) : P.eval t = (P0.eval t)^2 + (P1.eval t)^2 := by
    simp only [P,Polynomial.eval_add,Polynomial.eval_pow]
  have ha : P.eval (1/4 : Rat) ≠ 0 := by
    rw [he]
    exact ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _))
  have hb : P.eval (2 : Rat) ≠ 0 := by
    rw [he]
    exact ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1))
  have hp : P ≠ 0 := fun hz => ha (by rw [hz,Polynomial.eval_zero])
  refine ⟨P,ha,hb,?_,?_⟩
  · simpa only [Polynomial.IsRoot] using Polynomial.finite_setOf_isRoot hp
  · intro t ht
    have hgood : ∃ i : Fin 2, CurveConditions i t := by
      by_cases h : P0.eval t = 0
      · have h' : P1.eval t ≠ 0 := by
          intro hz
          apply ht
          rw [he,h,hz]
          norm_num
        exact ⟨1,H1 t h'⟩
      · exact ⟨0,H0 t h⟩
    obtain ⟨i,hC⟩ := hgood
    exact ⟨hC.parameter_ne,hC.denominator_ne,Lwh.solves t hC.denominator_ne,
      generic_minimum_of_conditions i t hC⟩

/-- Publication-facing existential formulation on the same open containing
both rational marks. The stronger source-bound witness statement is above. -/
theorem item9_rational_generic :
    ∃ P : Polynomial Rat,
      P.eval (1/4 : Rat) ≠ 0 ∧ P.eval (2 : Rat) ≠ 0 ∧
      {t : Rat | P.eval t = 0}.Finite ∧
      ∀ t : Rat, P.eval t ≠ 0 →
        (curvePoint t).Solves ∧
        (∀ v ∈ curveKernel t, v ∉ genericKnown t → 16 ≤ (numberedSupportK v).card) ∧
        ∃ v ∈ curveKernel t, v ∉ genericKnown t ∧ (numberedSupportK v).card = 16 := by
  obtain ⟨P,h0,h1,hfinite,h⟩ := rational_open_minimum_external_support
  refine ⟨P,h0,h1,hfinite,?_⟩
  intro t ht
  obtain ⟨_,_,hsol,hmin⟩ := h t ht
  obtain ⟨hlower,hw,hout,hsupp⟩ := hmin
  exact ⟨hsol,hlower,genericWitness t,hw,hout,hsupp⟩

end
end Brent.Paper2.RestrictedTangents.External

#print axioms Brent.Paper2.RestrictedTangents.External.curve_conditions_open
#print axioms Brent.Paper2.RestrictedTangents.External.generic_minimum_of_conditions
#print axioms Brent.Paper2.RestrictedTangents.External.rational_open_minimum_external_support
#print axioms Brent.Paper2.RestrictedTangents.External.item9_rational_generic
