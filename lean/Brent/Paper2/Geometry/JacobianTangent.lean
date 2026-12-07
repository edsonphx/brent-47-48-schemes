import Brent.Paper2.Geometry.ActualJacobianRank

/-! The independent rational Jacobian and tangent assertions are kept
separate from the nonlinear closure criteria, so constructing receiving
compatibility does not require the explicit rational kernel certificate. -/
namespace Brent.Paper2.Nonlinear.WeightedCyclicCompletion

/-- The Jacobian and tangent assertions are independent of every
remaining nonlinear closure premise. -/
theorem rank_and_tangent :
    actualJacobian.rank=2153 ∧
      Module.finrank Rat (LinearMap.ker (differential (dps48 Rat)))=151 :=
  ⟨dps48_actual_jacobian_rank,dps48_tangent_dimension_rat⟩

end Brent.Paper2.Nonlinear.WeightedCyclicCompletion
