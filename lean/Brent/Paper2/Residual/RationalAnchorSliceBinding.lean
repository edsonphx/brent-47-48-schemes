import Brent.Paper2.Residual.RationalAnchorCyclicData

/-! The original rational power-basis slice certificate, independently
of physical rank, residual charts and the normal-vector replay. -/
namespace Brent.Paper2.Residual.RationalAnchor
open scoped BigOperators
open Brent.Paper2.Nonlinear.Receiving
local instance : Fact (Nat.Prime 3943) := ⟨by norm_num⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem basis_binding : ∀ g : Fin 2, ∀ k i j : I,
    fromBasis g k i j=T g k i j := by decide +kernel

end Brent.Paper2.Residual.RationalAnchor
