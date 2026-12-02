import Brent.Paper2.Nonlinear.OddPairingAssembly

/-! The original slice-3 alternating pairing, assembled from exact
sparse source factors and four-variable graph coefficients. -/
namespace Brent.Paper2.Nonlinear.PhysicalSource
variable {K : Type*} [Field K] [CharZero K]

theorem pairing3 (b : Base K) (u : UnitOpen b) : lhs b 3=rhs b 3 :=
  pairing3_from_sparse b u

end Brent.Paper2.Nonlinear.PhysicalSource
