import Brent.Paper2.Spectral.Marked.Frame2
import Brent.Paper2.Spectral.Marked.Group1

/-! One independent 8 × 8 marked coefficient binding. -/
namespace Brent.Paper2.MarkedSpectral
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem bind12 :
    ∀ s k : Fin 8,
      frame2.mulVec (c1 s) k =
        ActualCore.markFactor (labels1 s, Mode.w, k) := by
  decide +kernel

end Brent.Paper2.MarkedSpectral
