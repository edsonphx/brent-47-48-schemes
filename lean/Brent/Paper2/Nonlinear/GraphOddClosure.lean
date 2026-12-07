import Brent.Paper2.Nonlinear.QuadraticRulingDescent
import Brent.Paper2.Nonlinear.BoundaryClosureIntegration

/-! The actual odd compatibility is closed by the complete graph
coefficient jet and its characteristic-zero quartic descent.  This
uses the unchanged physical source, marked receiving reference and
ordered local ring. No scalar-row, square-commutation, or derivative
hypothesis remains in these declarations. -/
namespace Brent.Paper2.Nonlinear.GraphOddClosure
open Residual Receiving
open MarkedDescentChart
noncomputable section

theorem actual_odd_zeros : OddZeros :=
  BoundaryClosureIdentities.oddZeros_of_cross_and_rulings
    GraphMovingCrossClosure.actual_generic_cross_zeros
    CubicObstruction.actual_cubic_ruling_closure
    QuadraticRulingDescent.actual_quadratic_ruling_closure

theorem actual_odd_commutation : Commute MarkedOdd.B MarkedOdd.C :=
  MarkedDescentFinal.descend_commute 2 3
    (MarkedDescentFinal.original_commutes
      GraphMovingCrossClosure.actual_generic_cross_zeros actual_odd_zeros).2

/-- All four final marked scalar rows vanish simultaneously. -/
theorem actual_marked_rows :
    RelativeSpectralCoordinates.rowData (MarkedCyclicClosure.defect 3) 0=0 := by
  have hz : MarkedCyclicClosure.defect 3=0 :=
    sub_eq_zero.mpr actual_odd_commutation.eq
  rw [hz]
  rfl

theorem actual_receiving_compatible : ActualPhysicalClosure.ReceivingCompatible :=
  MarkedDescentFinal.marked_receiving
    GraphMovingCrossClosure.actual_generic_cross_zeros actual_odd_zeros

theorem actual_dimension_and_jacobian :
    ringKrullDim DPS48LocalRing=151 ∧ actualJacobian.rank=2153 :=
  MarkedDescentFinal.marked_dimension_rank
    GraphMovingCrossClosure.actual_generic_cross_zeros actual_odd_zeros

theorem actual_local_dimension : ringKrullDim DPS48LocalRing=151 :=
  actual_dimension_and_jacobian.1

end
end Brent.Paper2.Nonlinear.GraphOddClosure
