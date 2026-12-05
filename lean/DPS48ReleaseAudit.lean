import Brent.Paper2.DPS48Closure
import Brent.Paper2.Geometry.MarkedRegularity
import Brent.Paper2.Residual.ActualPhysicalClosure

namespace Brent.Paper2.DPS48Release
theorem exactDimension : ringKrullDim DPS48LocalRing = 151 :=
  Brent.Paper2.dps48_local_dimension
theorem exactCombined :
    ringKrullDim DPS48LocalRing = 151 ∧ actualJacobian.rank = 2153 :=
  Brent.Paper2.dps48_dimension_and_jacobian
-- The public API keeps the original physical receiving family.
theorem exactReceiving : Residual.ActualPhysicalClosure.ReceivingCompatible :=
  Brent.Paper2.dps48_receiving_compatible
end Brent.Paper2.DPS48Release

#print axioms Brent.Paper2.DPS48Release.exactDimension
#print axioms Brent.Paper2.DPS48Release.exactCombined
#print axioms Brent.Paper2.DPS48Release.exactReceiving

#print axioms Brent.Paper2.dps48_receiving_compatible
#print axioms Brent.Paper2.dps48_local_dimension
#print axioms Brent.Paper2.dps48_dimension_and_jacobian
#print axioms Brent.Paper2.dps48_regular
