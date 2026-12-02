import Brent.Paper2.Residual.ActualAnchorInputData
import Brent.Paper2.Spectral.TransferJacobian
import Brent.Paper2.Residual.InverseReplay
import Mathlib.Tactic

/-! The actual u=1 anchor, reduced from the rational source archive
SHA256 671eda94983d5fb0743337c570ed269f556c6c65cd2f5888e1a7457b548f8764.
This is the modular input, not a claim of generic characteristic-zero
compatibility. The rational source binding is a separate obligation. -/
namespace Brent.Paper2.Residual.ActualAnchor
local instance : Fact (Nat.Prime 3943) := ⟨by norm_num⟩
set_option maxRecDepth 100000 in
theorem partition : ∀ e : Fin 256,
    (∃ i, selected i=e) ↔ ¬ ∃ j, omitted j=e := by decide
end Brent.Paper2.Residual.ActualAnchor
