import Brent.Paper2.Nonlinear.MarkedDescentNormalization
import Brent.Paper2.Residual.ActualReceiverFinalComposition

/-! Marked receiving compatibility and the original local dimension transfer.
The matrix normalization declarations retain their original qualified names
in the independently importable normalization module. -/
namespace Brent.Paper2.Nonlinear.MarkedDescentFinal
open MarkedDescentRoots MarkedDescentField
open MarkedDescentNaturality MarkedDescentPencils
open MarkedDescentChart
open Residual Receiving
open RelativeReceivingRoot (actualSource actualInput)
open RelativeSourceSubstitution (ctx)
open RelativeGraphSource (movingBase ne_of_regular)
open ActualReceiverRemainder (value iRef iRef_nonzero)
open PhysicalReference
open Receiving.ActualCrossQuotient
open scoped BigOperators
noncomputable section
local instance : DecidableEq Extension := Classical.decEq _
local instance : DecidableEq FormalField := Classical.decEq _

theorem marked_receiving (hc : CrossZeros) (ho : OddZeros) :
    ActualPhysicalClosure.ReceivingCompatible :=
  ActualReceiverFinalComposition.receiving_of_two_commutes
    (descend_commute 0 2 (original_commutes hc ho).1)
    (descend_commute 2 3 (original_commutes hc ho).2)

theorem marked_lower (hc : CrossZeros) (ho : OddZeros) :
    (151 : WithBot ℕ∞)≤ringKrullDim DPS48LocalRing :=
  (Geometry.MovingCoreSlice.catalogue_lower (marked_receiving hc ho)).trans
    Geometry.CatalogueFormalComparison.dimension_le

theorem marked_dimension_rank (hc : CrossZeros) (ho : OddZeros) :
    ringKrullDim DPS48LocalRing=151 ∧ actualJacobian.rank=2153 :=
  ActualReceiverFinalComposition.dimension_and_rank_of_two_commutes
    (descend_commute 0 2 (original_commutes hc ho).1)
    (descend_commute 2 3 (original_commutes hc ho).2)

end
end Brent.Paper2.Nonlinear.MarkedDescentFinal
