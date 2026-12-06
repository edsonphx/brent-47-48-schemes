import Brent.Paper2.Spectral.Marked.PhysicalPivots
import Brent.Paper2.Residual.InverseReplay
import Mathlib.Tactic

namespace Brent.Paper2.Spectral.MarkedPhysical

local instance : Fact (Nat.Prime 3943) := ⟨by norm_num⟩

/-- Modular nonvanishing of the reconstructed marked 172-minor.
The inverse product is checked against the chart Jacobian itself.
Independent exact reconstruction gave residue 2311 modulo 3943. -/
def invF := Residual.InverseReplay.inverse minorF

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem inverse_entries : ∀ i j : Fin 172,
    (invF*minorF) i j=(1 : Matrix (Fin 172) (Fin 172) (ZMod 3943)) i j := by decide +kernel

theorem minor_nonzero_mod3943 : minorF.det≠0 :=
  Residual.InverseReplay.det_nonzero minorF (Matrix.ext inverse_entries)

end Brent.Paper2.Spectral.MarkedPhysical
