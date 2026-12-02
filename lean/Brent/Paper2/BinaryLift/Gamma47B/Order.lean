import Brent.Paper2.BinaryLift.Base

namespace Brent.Paper2
open Brent.PackedRank
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem aug_gamma47B_order : ∀ i : Fin 2117, checkOrder (augmentedTrace .gamma47B) i = true := by decide +kernel

end Brent.Paper2
