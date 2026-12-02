import Brent.Paper2.Nonlinear.Agent61BoundaryClosurePhysical
import Brent.Paper2.Nonlinear.Agent55OddRankAlternative
import Brent.Paper2.Nonlinear.Agent33MarkedDescentFinal

/-! The generic finite-boundary hypothesis is removed from both
complete odd-rank routes. This module depends only on the shared
rank and descent modules, not on the coordinator's new modules. -/
namespace Brent.Paper2.Nonlinear.Agent61BoundaryClosure
open scoped BigOperators
open Agent44OddClosure
open Agent30OddRankSource (K)
open Agent30OddRankActual (physical)
open Agent30OddRankBoundary (genericQuadratic)
open Agent30OddRankElimination (boundaryNumerator)
noncomputable section
local instance : DecidableEq K := Classical.decEq K
set_option maxHeartbeats 0

/-- All 64 finite-boundary rows are now supplied by the actual
left cross coefficients, without a separate BoundaryClosure input. -/
theorem boundary_rows_of_left (hx : LeftCrossZeros) (i : Fin 64) :
    AdjoinRoot.mk genericQuadratic (boundaryNumerator vector i)=0 := by
  have hB := boundaryClosure_of_left_cross hx
  rw [← evalIndex_decode i,boundary_physical_binding]
  rw [hB _] <;> rfl

theorem oddZeros_of_cross_and_rulings
    (hx : Agent33MarkedDescentChart.CrossZeros)
    (h3 : CubicRulingClosure) (h2 : QuadraticRulingClosure) :
    Agent33MarkedDescentChart.OddZeros :=
  oddZeros_of_physical_closure hx (boundaryClosure_of_cross hx) h3 h2

/-- The 447+1 alternative no longer needs a finite-boundary premise.
Only the actual cross closure, cubic ruling and one physical
coordinate remain. -/
theorem oddZeros_of_cross_cubic_coordinate
    (hx : Agent33MarkedDescentChart.CrossZeros)
    (h3 : CubicRulingClosure) (h0 : vector 0=0) :
    Agent33MarkedDescentChart.OddZeros := by
  apply vector_is_marked.mpr
  apply Agent55OddRankAlternative.physical_kernel_of_rows vector
    (interior_rows hx) (boundary_rows_of_left hx.1) _ h0
  intro i hi hj
  by_cases hin : i.val<232
  · exact infinity_rows i hi hin
  · have h104 : ¬i.val<104 := by omega
    have h168 : ¬i.val<168 := by omega
    simp only [Agent30OddRankPolynomial.row,if_neg h104,if_neg h168,if_neg hin,if_pos hj]
    rw [cubic_row_exact,h3 _] <;> rfl

theorem dimension_rank_of_cross_and_rulings
    (hx : Agent33MarkedDescentChart.CrossZeros)
    (h3 : CubicRulingClosure) (h2 : QuadraticRulingClosure) :
    ringKrullDim DPS48LocalRing=151 ∧ actualJacobian.rank=2153 :=
  Agent33MarkedDescentFinal.marked_dimension_rank hx
    (oddZeros_of_cross_and_rulings hx h3 h2)

theorem dimension_rank_of_cross_cubic_coordinate
    (hx : Agent33MarkedDescentChart.CrossZeros)
    (h3 : CubicRulingClosure) (h0 : vector 0=0) :
    ringKrullDim DPS48LocalRing=151 ∧ actualJacobian.rank=2153 :=
  Agent33MarkedDescentFinal.marked_dimension_rank hx
    (oddZeros_of_cross_cubic_coordinate hx h3 h0)

end
end Brent.Paper2.Nonlinear.Agent61BoundaryClosure
