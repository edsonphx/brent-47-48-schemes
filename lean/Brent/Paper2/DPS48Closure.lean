import Brent.Paper2.Nonlinear.ActualGraphDerivativeClosure
import Brent.Paper2.Nonlinear.ActualMarkedOddClosure
import Brent.Paper2.Residual.ActualReceiverFinalComposition

/-! The unconditional public DPS48 statements, attached to the original
ordered rational decomposition, physical receiving coefficients and
selected formal root. Both marked commutators are supplied by exact
characteristic-zero graph jets and descent through the regular source. -/
namespace Brent.Paper2

/-- Compatibility of the original physical receiving family. -/
theorem dps48_receiving_compatible :
    Residual.ActualPhysicalClosure.ReceivingCompatible :=
  Residual.ActualReceiverFinalComposition.receiving_of_two_commutes
    (Nonlinear.Receiving.ActualGraphDerivativeClosure.actual_marked_cross 0)
    (Nonlinear.Receiving.ActualMarkedOddClosure.actual_odd_commute 0)

/-- Local Krull dimension at the unchanged ordered DPS48 point. -/
theorem dps48_local_dimension : ringKrullDim DPS48LocalRing=151 :=
  dps48_localDimension_eq_151 dps48_receiving_compatible

/-- The local dimension and Jacobian rank refer to the same original
ordered decomposition and require no external compatibility premise. -/
theorem dps48_dimension_and_jacobian :
    ringKrullDim DPS48LocalRing=151 ∧ actualJacobian.rank=2153 :=
  dps48_dimension_and_rank dps48_receiving_compatible

end Brent.Paper2
