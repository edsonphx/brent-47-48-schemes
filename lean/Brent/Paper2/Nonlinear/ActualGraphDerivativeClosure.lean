import Brent.Paper2.Nonlinear.MovingDiagonalCross
import Brent.Paper2.Nonlinear.GraphEvenPencilBalance
import Brent.Paper2.Nonlinear.MovingCrossMixedDegree
import Brent.Paper2.Nonlinear.MovingArchiveAxisTransport
import Brent.Paper2.Nonlinear.GraphDerivativeObligations

/-! Assemble the three actual graph derivative obligations. All inputs
come from original characteristic-zero identities transported through
the regular localization, with the selected roots and common pivot. -/
namespace Brent.Paper2.Nonlinear.Receiving.ActualGraphDerivativeClosure
open FirstJetPath CrossBoundary GraphDerivative
open RankGraph GraphRankLocal (L) GraphRankPhysical (physicalBase)
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _

theorem actual_reduced_diagonal_tangent : ReducedDiagonalTangent o := by
  intro s i j _
  rw [movingReduced,reduceJet_on_cubic _ _ _ _
      (GraphEvenPencilBalance.actual_diagonal_cubic_zero o),
    MovingDiagonalCross.actual_raw_diagonal_zero]
  rfl

include o

/-- The first original pure axis closes without mixed, diagonal, or
archive binding premises. -/
theorem actual_single_axis : WeightedCyclicCompletion.SingleAxis :=
  first_axis_of_tangents o
    (fun s i j _ => MovingReferenceTransport.actual_mixed_tangent o s i j)
    (actual_reduced_diagonal_tangent o)
    (MovingArchiveAxisTransport.actual_archive_axis_binding o 0)

/-- Independent derivative-and-descent closure of the actual first
marked cross commutator. -/
theorem actual_marked_cross : Commute MarkedDescentFinal.Z MarkedOdd.B :=
  marked_cross_of_single_axis (actual_single_axis o)

end
end Brent.Paper2.Nonlinear.Receiving.ActualGraphDerivativeClosure
