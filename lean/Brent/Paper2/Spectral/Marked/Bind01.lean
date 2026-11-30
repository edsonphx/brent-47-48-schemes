import Brent.Paper2.Spectral.Marked.Frame1
import Brent.Paper2.Spectral.Marked.Group0

/-! One independent 8 × 8 marked coefficient binding. -/
namespace Brent.Paper2.MarkedSpectral
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem bind01 :
    ∀ s k : Fin 8,
      frame1.mulVec (b0 s) k =
        ActualCore.markFactor (labels0 s, Mode.v, k) := by
  decide

end Brent.Paper2.MarkedSpectral
