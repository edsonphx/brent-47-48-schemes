import Brent.Paper2.Caldrix.External.CurveGeometry
import Brent.Paper2.Caldrix.External.OpenRegular

/-! GEOMETRIX: regularity at the actual LWH marks of every gauge entry,
transported chart coordinate, and entry of the 147-row certificate.
No expanded determinants or new numerical rank checks are needed. -/
namespace Brent.Paper2.Caldrix.External
open Brent Brent.Paper2.Early.Helios
open OpenRegular
open scoped BigOperators
noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem mark_lwh_den_ne (i : Fin 2) :
    eval (Dimetrix.specialParameter i : Rat) Lwh.family.den ≠ 0 := by
  fin_cases i <;> decide +kernel

theorem reg_point_u (a : Rat) (hd : eval a Lwh.family.den ≠ 0)
    (s : Terms) (x : Entry) :
    RegularAt a (fun t => (curvePoint t).u s x) :=
  reg_div (reg_eval a _) (reg_eval a _) hd

theorem reg_point_v (a : Rat) (hd : eval a Lwh.family.den ≠ 0)
    (s : Terms) (x : Entry) :
    RegularAt a (fun t => (curvePoint t).v s x) :=
  reg_div (reg_eval a _) (reg_eval a _) hd

theorem reg_point_w (a : Rat) (hd : eval a Lwh.family.den ≠ 0)
    (s : Terms) (x : Entry) :
    RegularAt a (fun t => (curvePoint t).w s x) :=
  reg_div (reg_eval a _) (reg_eval a _) hd

theorem reg_point_coordinate (a : Rat) (hd : eval a Lwh.family.den ≠ 0)
    (x : RatV) :
    RegularAt a (fun t => (curvePoint t).coordinates x) := by
  rcases x with ⟨s,m,b⟩
  cases m
  · exact reg_point_u a hd s b
  · exact reg_point_v a hd s b
  · exact reg_point_w a hd s b

theorem reg_vertex_coefficient (a : Rat) (hd : eval a Lwh.family.den ≠ 0)
    (g : Fin 3) (i j : Fin 4) (s : Terms) (m : Mode) (b c : Fin 4) :
    RegularAt a (fun t => (curvePoint t).vertexUnitCoefficient g i j s m b c) := by
  cases m <;> simp only [Decomposition.vertexUnitCoefficient] <;>
    split_ifs <;>
    first
    | exact reg_const a 0
    | exact reg_point_u a hd _ _
    | exact reg_point_v a hd _ _
    | exact reg_point_w a hd _ _
    | exact reg_neg (reg_point_u a hd _ _)
    | exact reg_neg (reg_point_v a hd _ _)
    | exact reg_neg (reg_point_w a hd _ _)

theorem reg_orbit_coefficient (a : Rat) (hd : eval a Lwh.family.den ≠ 0)
    (g : Orbit.Generator 48) (x : RatV) :
    RegularAt a (fun t => Orbit.coefficient (curvePoint t) g x) := by
  rcases x with ⟨s,m,b,c⟩
  by_cases h : g.val < 48
  · simpa only [Orbit.coefficient,if_pos h] using
      reg_vertex_coefficient a hd (Fin.ofNat 3 (g.val/16))
        (Fin.ofNat 4 (g.val/4)) (Fin.ofNat 4 g.val) s m b c
  · cases m
    · simp only [Orbit.coefficient,if_neg h]
      exact reg_mul (reg_const a (Orbit.scalarDirection g s 0)) (reg_point_u a hd s (b,c))
    · simp only [Orbit.coefficient,if_neg h]
      exact reg_mul (reg_const a (Orbit.scalarDirection g s 1)) (reg_point_v a hd s (b,c))
    · simp only [Orbit.coefficient,if_neg h]
      exact reg_mul (reg_const a (-(Orbit.scalarDirection g s 0 + Orbit.scalarDirection g s 1)))
        (reg_point_w a hd s (b,c))

theorem reg_gauge (i : Fin 2) (z : ScalingIndex) :
    RegularAt (Dimetrix.specialParameter i : Rat) (fun t => curveGaugeValue i t z) :=
  reg_point_coordinate _ (mark_lwh_den_ne i) _

theorem marked_gauge_ne (i : Fin 2) (z : ScalingIndex) :
    curveGaugeValue i (Dimetrix.specialParameter i) z ≠ 0 :=
  ratGaugeValue_nonzero i z

theorem reg_scale (i : Fin 2) (z : ScalingIndex) (x : Fin 2304) :
    RegularAt (Dimetrix.specialParameter i : Rat) (fun t => curveScale i t z x) := by
  change RegularAt _ (fun t =>
    Orbit.coefficient (curvePoint t) (Vectrix.termIndex z.1 z.2)
      ((variableNumber 48).symm x) / curveGaugeValue i t z)
  exact reg_div (reg_orbit_coefficient _ (mark_lwh_den_ne i) _ _)
    (reg_gauge i z) (marked_gauge_ne i z)

theorem reg_derivative (a : Rat) (q : Coeffs) :
    RegularAt a (fun t => Transverse.derivativeEval t q) := by
  induction q with
  | nil => exact reg_const a 0
  | cons z q ih =>
    exact reg_add (reg_eval a q) (reg_mul (reg_id a) ih)

theorem reg_quotient_velocity (a : Rat) (N D : Coeffs)
    (hd : eval a D ≠ 0) :
    RegularAt a (fun t => Transverse.quotientVelocity t N D) := by
  unfold Transverse.quotientVelocity
  apply reg_div
  · exact reg_sub (reg_mul (reg_derivative a N) (reg_eval a D))
      (reg_mul (reg_eval a N) (reg_derivative a D))
  · simpa only [pow_two] using reg_mul (reg_eval a D) (reg_eval a D)
  · exact pow_ne_zero 2 hd

theorem reg_curve_velocity (a : Rat) (hd : eval a Lwh.family.den ≠ 0)
    (x : RatV) :
    RegularAt a (fun t => (Transverse.curveVelocity t).coordinates x) := by
  rcases x with ⟨s,m,b⟩
  cases m <;> exact reg_quotient_velocity a _ _ hd

theorem reg_transport_map (a : Rat) (ha : a ≠ 0) (c : Fin 4)
    (m : Mode) (x y : Entry) :
    RegularAt a (fun t => (Dimetrix.Saturation.polyMap c m).at t x y) :=
  reg_div (reg_eval a _) (reg_eval a _) (Dimetrix.Saturation.mapDen_ne c m a ha)

theorem reg_weight (a : Rat) (ha : a ≠ 0) (w : Weight) :
    RegularAt a (fun t => w.at t) :=
  reg_div (reg_eval a _) (reg_eval a _) (w.den_ne a ha)

/-- Regularity of the four actual chart velocities, including the
reciprocal correction weights and every entry of the transport maps.
The derivative at h=0 is constant in t. -/
theorem reg_chart_coordinate (a : Rat) (ha : a ≠ 0)
    (c : Fin 4) (x : RatV) :
    RegularAt a (fun t => (Transverse.chartVelocity c t).coordinates x) := by
  rcases x with ⟨s,m,b⟩
  simp only [Dimetrix.Saturation.chartVelocity_binding,Transverse.transportVelocity,
    Dimetrix.Saturation.polyMap_binding]
  by_cases hs : s ∈ Dimetrix.support c
  · cases m
    · change RegularAt a (fun t =>
        (if s ∈ Dimetrix.support c then
          ∑ y : Entry, (Dimetrix.Saturation.polyMap c .u).at t b y *
            (Transverse.familyVelocity (Dimetrix.chartData c) (0 : Rat)).u s y
         else 0))
      simp only [if_pos hs]
      apply reg_sum
      intro y _
      exact reg_mul (reg_transport_map a ha c .u b y) (reg_const a _)
    · change RegularAt a (fun t =>
        (if s ∈ Dimetrix.support c then
          (Dimetrix.weight c s).at t *
            (∑ y : Entry, (Dimetrix.Saturation.polyMap c .v).at t b y *
              (Transverse.familyVelocity (Dimetrix.chartData c) (0 : Rat)).v s y)
         else 0))
      simp only [if_pos hs]
      apply reg_mul (reg_weight a ha _)
      apply reg_sum
      intro y _
      exact reg_mul (reg_transport_map a ha c .v b y) (reg_const a _)
    · change RegularAt a (fun t =>
        (if s ∈ Dimetrix.support c then
          (Dimetrix.weight c s).inv.at t *
            (∑ y : Entry, (Dimetrix.Saturation.polyMap c .w).at t b y *
              (Transverse.familyVelocity (Dimetrix.chartData c) (0 : Rat)).w s y)
         else 0))
      simp only [if_pos hs]
      apply reg_mul (reg_weight a ha _)
      apply reg_sum
      intro y _
      exact reg_mul (reg_transport_map a ha c .w b y) (reg_const a _)
  · cases m <;>
      simpa only [Decomposition.coordinates,patch,if_neg hs,Transverse.zeroPoint] using
        reg_const a 0

theorem reg_chart (i : Fin 2) (c : Fin 4) (x : Fin 2304) :
    RegularAt (Dimetrix.specialParameter i : Rat) (fun t => curveChart i t c x) :=
  reg_chart_coordinate _ (Dimetrix.specialParameter_ne i) _ _

theorem reg_pivot_entry (i : Fin 2) (k j : Fin 4) :
    RegularAt (Dimetrix.specialParameter i : Rat) (fun t =>
      chartPivots (markGauge i) (curveScale i t) (curveChart i t) k j) := by
  simp only [chartPivots,removeScale,removeScalePart,Pi.sub_apply,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply reg_sub (reg_chart i j (corePivot k))
  apply reg_sum
  intro z _
  exact reg_mul (reg_chart i j (gaugeCoord (markGauge i) z))
    (reg_scale i z (corePivot k))

theorem reg_chart_pivot_det (i : Fin 2) :
    RegularAt (Dimetrix.specialParameter i : Rat) (fun t =>
      (chartPivots (markGauge i) (curveScale i t) (curveChart i t)).det) :=
  reg_det _ (reg_pivot_entry i)

theorem marked_chart_pivot_ne (i : Fin 2) :
    (chartPivots (markGauge i) (curveScale i (Dimetrix.specialParameter i))
      (curveChart i (Dimetrix.specialParameter i))).det ≠ 0 :=
  ratPivot_nonzero i

theorem reg_external_coordinate (a : Rat) (x : RatV) :
    RegularAt a (fun t => (variation t).coordinates x) := by
  rcases x with ⟨s,m,b⟩
  cases m <;> exact reg_eval a _

theorem reg_combined_row (a : Rat) (ha : a ≠ 0)
    (hd : eval a Lwh.family.den ≠ 0)
    (dir : Fin 141 → Orbit.Generator 48) (j : Fin 147) (x : RatV) :
    RegularAt a (fun t => Transverse.rows t dir j x) := by
  by_cases h₁ : j.val < 141
  · simp only [Transverse.rows,dif_pos h₁]
    exact reg_orbit_coefficient a hd _ x
  · by_cases h₂ : j.val = 141
    · simp only [Transverse.rows,dif_neg h₁,if_pos h₂]
      exact reg_curve_velocity a hd x
    · by_cases h₃ : j.val < 146
      · simp only [Transverse.rows,dif_neg h₁,if_neg h₂,dif_pos h₃]
        exact reg_chart_coordinate a ha _ x
      · simp only [Transverse.rows,dif_neg h₁,if_neg h₂,dif_neg h₃]
        exact reg_external_coordinate a x

def markColumns (i : Fin 2) : Fin 147 → Fin 2304 :=
  if i = 0 then Transverse.Quarter.columns else Transverse.Two.columns

theorem marked_combined_det_ne (i : Fin 2) :
    (Transverse.projected (Dimetrix.specialParameter i : Rat)
      chosenOrbit (markColumns i)).det ≠ 0 := by
  fin_cases i
  · change (Transverse.projected (1/4 : Rat) Dimetrix.Saturation.chosen
        Transverse.Quarter.columns).det ≠ 0
    rw [Dimetrix.Saturation.chosen_quarter]
    exact Transverse.Quarter.minor_nonzero
  · change (Transverse.projected (2 : Rat) Dimetrix.Saturation.chosen
        Transverse.Two.columns).det ≠ 0
    rw [Dimetrix.Saturation.chosen_two]
    exact Transverse.Two.minor_nonzero

theorem reg_combined_det (i : Fin 2) :
    RegularAt (Dimetrix.specialParameter i : Rat) (fun t =>
      (Transverse.projected t chosenOrbit (markColumns i)).det) := by
  apply reg_det
  intro j k
  change RegularAt _ (fun t => Transverse.rows t chosenOrbit j
    ((variableNumber 48).symm (markColumns i k)))
  exact reg_combined_row _ (Dimetrix.specialParameter_ne i)
    (mark_lwh_den_ne i) _ _ _

end
end Brent.Paper2.Caldrix.External

#print axioms Brent.Paper2.Caldrix.External.reg_chart_coordinate
#print axioms Brent.Paper2.Caldrix.External.reg_chart_pivot_det
#print axioms Brent.Paper2.Caldrix.External.reg_combined_det
