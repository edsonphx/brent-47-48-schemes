import Brent.Paper2.Nonlinear.EvenPairingAssembly

/-! The original slice-0 alternating pairing, assembled from exact
sparse source factors and four-variable graph coefficients. -/
namespace Brent.Paper2.Nonlinear.PhysicalSource
variable {K : Type*} [Field K] [CharZero K]

theorem pairing0 (b : Base K) (u : UnitOpen b) : lhs b 0=rhs b 0 :=
  pairing0_from_sparse b u

end Brent.Paper2.Nonlinear.PhysicalSource
