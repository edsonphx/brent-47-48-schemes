import Brent.Paper2.Nonlinear.OddPairingAssembly

/-! The original slice-2 alternating pairing, assembled from exact
sparse source factors and four-variable graph coefficients. -/
namespace Brent.Paper2.Nonlinear.PhysicalSource
variable {K : Type*} [Field K] [CharZero K]

theorem pairing2 (b : Base K) (u : UnitOpen b) : lhs b 2=rhs b 2 :=
  pairing2_from_sparse b u

end Brent.Paper2.Nonlinear.PhysicalSource
