import Brent.Paper2.Residual.RationalCyclicCoefficientTransport
import Brent.Paper2.Residual.RationalReduction

/-! The original finite coefficient reduction certificate, independently
of the rational reference, normal-vector and residual-rank replays. -/
namespace Brent.Paper2.Residual.RationalAnchor
local instance : Fact (Nat.Prime 3943) := ⟨by norm_num⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient_reduction : ∀ g : Fin 2, ∀ k : I, ∀ j : Fin 4,
    RationalReduction.good (p:=3943) (coefficients g k j) ∧
      RationalReduction.red (p:=3943) (coefficients g k j)=ActualAnchor.coefficient g k j := by
  intro g k j
  exact RationalAnchorReduction.coefficient_binding g k j

end Brent.Paper2.Residual.RationalAnchor
