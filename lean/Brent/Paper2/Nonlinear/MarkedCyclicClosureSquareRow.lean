import Brent.Paper2.Nonlinear.MarkedCyclicClosureRows
import Brent.Paper2.Nonlinear.BoundaryClosureIntegration
import Brent.Paper2.Nonlinear.WeightedCyclicCompletionAlternative

/-! Compatibility module for the marked square-row and alternative physical
scalar criteria. The square-row criterion is available independently. -/
namespace Brent.Paper2.Nonlinear.MarkedCyclicClosure
noncomputable section
section Marked
/-- An exact three-premise interface using the denominator-cleared
physical scalar, with no independent finite-boundary assumption. -/
theorem dimension_rank_of_cross_cubic_raw
    (hx : MarkedDescentChart.CrossZeros)
    (h3 : OddClosure.CubicRulingClosure)
    (h0 : WeightedCyclicCompletion.coordinateRaw.c*WeightedCyclicCompletion.coordinateCubic.ccd=
      WeightedCyclicCompletion.coordinateRaw.ccd*WeightedCyclicCompletion.coordinateCubic.c) :
    ringKrullDim DPS48LocalRing=151 ∧ actualJacobian.rank=2153 :=
  BoundaryClosureIdentities.dimension_rank_of_cross_cubic_coordinate hx h3
    (WeightedCyclicCompletion.coordinate_zero_iff_raw.mpr h0)

end Marked
end
end Brent.Paper2.Nonlinear.MarkedCyclicClosure
