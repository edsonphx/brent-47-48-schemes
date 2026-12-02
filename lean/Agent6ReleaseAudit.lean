import Brent
import Brent.Paper2.Geometry.ActualJacobianRank
import Brent.Paper2.Residual.ActualPhysicalClosure

namespace Brent.Paper2.Agent6Release
theorem exactDimension : ringKrullDim DPS48LocalRing = 151 :=
  Brent.Paper2.dps48_local_dimension
theorem exactCombined :
    ringKrullDim DPS48LocalRing = 151 ∧ actualJacobian.rank = 2153 :=
  Brent.Paper2.dps48_dimension_and_jacobian
-- Proposed public API name, to be coordinated with Agent 5.
theorem exactReceiving : Residual.ActualPhysicalClosure.ReceivingCompatible :=
  Brent.Paper2.dps48_receiving_compatible
end Brent.Paper2.Agent6Release

#print axioms Brent.Paper2.Agent6Release.exactDimension
#print axioms Brent.Paper2.Agent6Release.exactCombined
#print axioms Brent.Paper2.Agent6Release.exactReceiving
