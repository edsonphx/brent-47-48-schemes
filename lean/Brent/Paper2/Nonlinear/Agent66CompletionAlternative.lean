import Brent.Paper2.Nonlinear.Agent44OddClosureFinal
import Brent.Paper2.Nonlinear.Agent55OddRankAlternative
import Brent.Paper2.Nonlinear.Agent48SingleOdd
import Brent.Paper2.Nonlinear.Agent38ComplementBindingElimination

/-! Final dependency integration, using the actual 447+1 generic odd
certificate. No quadratic ruling closure is needed on this route.
The remaining scalar is exposed in the original common-pivot basis,
not inferred from a residue-field evaluation. -/
namespace Brent.Paper2.Nonlinear.Agent66Completion
open scoped BigOperators
open Agent44OddClosure
open Receiving
open Agent30OddRankSource (K base firstRoot secondRoot)
open Agent30OddRankActual (physical)
noncomputable section
local instance : DecidableEq K := Classical.decEq K
set_option maxHeartbeats 0

/-- All rows retained by the alternative minor are supplied by the
actual interior, boundary, infinity and cubic-ruling identities. -/
theorem oddZeros_of_coordinate
    (hx : Agent33MarkedDescentChart.CrossZeros)
    (hB : BoundaryClosure) (h3 : CubicRulingClosure)
    (h0 : vector 0=0) : Agent33MarkedDescentChart.OddZeros := by
  apply vector_is_marked.mpr
  apply Agent55OddRankAlternative.physical_kernel_of_rows vector (interior_rows hx) _ _ h0
  · intro i
    rw [← evalIndex_decode i,boundary_physical_binding]
    rw [hB _] <;> rfl
  · intro i hi hj
    by_cases hin : i.val<232
    · exact infinity_rows i hi hin
    · have h104 : ¬i.val<104 := by omega
      have h168 : ¬i.val<168 := by omega
      simp only [Agent30OddRankPolynomial.row,if_neg h104,if_neg h168,if_neg hin,if_pos hj]
      rw [cubic_row_exact,h3 _] <;> rfl

/-- The exact coordinate selected by the new minor is the (0,0)
entry of the LEFT reduced linear c coefficient. -/
theorem coordinate_entry :
    vector 0 = Agent29FinalRemainder.coefficient base actualInput
      firstRoot secondRoot 0 0 0 0 := by
  rfl

def coordinateRaw : CubicReduction.Coeff K :=
  Agent29FinalRemainder.unreduced base actualInput firstRoot secondRoot 0 0 0

def coordinateCubic : CubicReduction.Coeff K :=
  ActualCubic.chartCoeff base firstRoot secondRoot

/-- Preserve the mixed-cubic subtraction contribution in column zero. -/
theorem coordinate_formula :
    vector 0 = coordinateRaw.c -
      (coordinateRaw.ccd / coordinateCubic.ccd)*coordinateCubic.c := by
  rw [coordinate_entry]
  rfl

/-- Exact denominator-cleared scalar obstruction at the actual source.
Only the independently established nonzero mixed pivot is cancelled. -/
theorem coordinate_zero_iff_raw :
    vector 0=0 ↔
      coordinateRaw.c*coordinateCubic.ccd=
        coordinateRaw.ccd*coordinateCubic.c := by
  have hq : coordinateCubic.ccd≠0 := Agent34PhysicalUnits.actual_ccd_nonzero
  rw [coordinate_formula,sub_eq_zero]
  constructor
  · intro h
    calc
      coordinateRaw.c*coordinateCubic.ccd =
          ((coordinateRaw.ccd/coordinateCubic.ccd)*coordinateCubic.c)*
            coordinateCubic.ccd := by rw [h]
      _ = coordinateRaw.ccd*coordinateCubic.c := by
        field_simp [hq]
  · intro h
    apply (mul_right_cancel₀ hq)
    calc
      coordinateRaw.c*coordinateCubic.ccd =
          coordinateRaw.ccd*coordinateCubic.c := h
      _ = ((coordinateRaw.ccd/coordinateCubic.ccd)*coordinateCubic.c)*
            coordinateCubic.ccd := by field_simp [hq]

/-- The alternative scalar really replaces the quadratic ruling
hypothesis; the original marked local ring is unchanged. -/
theorem dimension_rank_of_axes_boundary_cubic_coordinate
    (ha : ActualGenericCrossClosure.axes)
    (hB : BoundaryClosure) (h3 : CubicRulingClosure)
    (h0 : coordinateRaw.c*coordinateCubic.ccd=
      coordinateRaw.ccd*coordinateCubic.c) :
    ringKrullDim DPS48LocalRing=151 ∧ actualJacobian.rank=2153 := by
  have hx := ActualGenericCrossClosure.crossZeros_of_axes ha
  have ho := oddZeros_of_coordinate hx hB h3 (coordinate_zero_iff_raw.mpr h0)
  exact Agent33MarkedDescentFinal.marked_dimension_rank hx ho

/-- Under the common retained physical hypotheses, the original
quadratic closure implies the replacement scalar without using
modular vanishing. -/
theorem coordinate_of_quadratic
    (hx : Agent33MarkedDescentChart.CrossZeros)
    (hB : BoundaryClosure) (h3 : CubicRulingClosure)
    (h2 : QuadraticRulingClosure) : vector 0=0 := by
  have hz := vector_is_marked.mp (oddZeros_of_physical_closure hx hB h3 h2)
  exact congrFun hz 0

/-- The Jacobian and tangent assertions are independent of every
remaining nonlinear closure premise. -/
theorem rank_and_tangent :
    actualJacobian.rank=2153 ∧
      Module.finrank Rat (LinearMap.ker (differential (dps48 Rat)))=151 :=
  ⟨dps48_actual_jacobian_rank,dps48_tangent_dimension_rat⟩

end
end Brent.Paper2.Nonlinear.Agent66Completion
