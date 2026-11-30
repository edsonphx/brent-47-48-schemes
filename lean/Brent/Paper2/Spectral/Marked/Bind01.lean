import Brent.Paper2.Spectral.Marked.Frame1
import Brent.Paper2.Spectral.Marked.Group0

/-! Audit of the independently transcribed raw and canonical tables.

The raw section currently disagrees with the canonical frame product
at exactly two entries of term 15, mode v. Preserve the raw table
until the original section.json archive is available. The candidate
below corrects the marked values ONLY; it is not a corrected generic
rational section. -/
namespace Brent.Paper2.MarkedSpectral

def candidateMarkFactor (x : Core.FactorSlot) : Rat :=
  if x = (15, Mode.v, 4) then 0
  else if x = (15, Mode.v, 5) then 2
  else ActualCore.markFactor x

theorem raw_discrepancy :
    ActualCore.markFactor (15, Mode.v, 4)=2 ∧
    ActualCore.markFactor (15, Mode.v, 5)=0 ∧
    frame1.mulVec (b0 3) 4=0 ∧
    frame1.mulVec (b0 3) 5=2 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem bind01_except :
    ∀ s k : Fin 8,
      (s=3 ∧ (k=4 ∨ k=5)) ∨
        frame1.mulVec (b0 s) k =
          ActualCore.markFactor (labels0 s, Mode.v, k) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem bind01 :
    ∀ s k : Fin 8,
      frame1.mulVec (b0 s) k =
        candidateMarkFactor (labels0 s, Mode.v, k) := by decide

end Brent.Paper2.MarkedSpectral
