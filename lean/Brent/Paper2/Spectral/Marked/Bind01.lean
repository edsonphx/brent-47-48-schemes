import Brent.Paper2.Spectral.Marked.Frame1
import Brent.Paper2.Spectral.Marked.Group0

/-! Direct binding to the corrected raw marked section.
The legacy transposition is retained only for regression auditing. -/
namespace Brent.Paper2.MarkedSpectral

def legacyMarkFactor (x : Core.FactorSlot) : Rat :=
  if x = (15, Mode.v, 4) then ActualCore.markFactor (15, Mode.v, 5)
  else if x = (15, Mode.v, 5) then ActualCore.markFactor (15, Mode.v, 4)
  else ActualCore.markFactor x

/-- Compatibility alias for audit scripts written before the table repair. -/
abbrev candidateMarkFactor := ActualCore.markFactor

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem raw_discrepancy :
    legacyMarkFactor (15, Mode.v, 4)=2 ∧
    legacyMarkFactor (15, Mode.v, 5)=0 ∧
    ActualCore.markFactor (15, Mode.v, 4)=0 ∧
    ActualCore.markFactor (15, Mode.v, 5)=2 ∧
    frame1.mulVec (b0 3) 4=0 ∧
    frame1.mulVec (b0 3) 5=2 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem bind01 : ∀ s k : Fin 8,
    frame1.mulVec (b0 s) k =
      ActualCore.markFactor (labels0 s, Mode.v, k) := by decide +kernel

end Brent.Paper2.MarkedSpectral
