import Brent.Paper2.Nonlinear.BoundaryClosurePhysical
import Brent.Paper2.Nonlinear.MarkedDescentFinal

/-! The full physical odd-rank route, with finite-boundary rows supplied by the
actual cross equations. The separate coordinate-based alternative is not needed here. -/
namespace Brent.Paper2.Nonlinear.BoundaryClosureIdentities
open scoped BigOperators
open OddClosure
open OddRankSource (K)
open OddRankActual (physical)
open OddRankBoundary (genericQuadratic)
open OddRankElimination (boundaryNumerator)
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
    (hx : MarkedDescentChart.CrossZeros)
    (h3 : CubicRulingClosure) (h2 : QuadraticRulingClosure) :
    MarkedDescentChart.OddZeros :=
  oddZeros_of_physical_closure hx (boundaryClosure_of_cross hx) h3 h2

theorem dimension_rank_of_cross_and_rulings
    (hx : MarkedDescentChart.CrossZeros)
    (h3 : CubicRulingClosure) (h2 : QuadraticRulingClosure) :
    ringKrullDim DPS48LocalRing=151 ∧ actualJacobian.rank=2153 :=
  MarkedDescentFinal.marked_dimension_rank hx
    (oddZeros_of_cross_and_rulings hx h3 h2)

end
end Brent.Paper2.Nonlinear.BoundaryClosureIdentities
