import Brent.Paper2.BinaryLift.Base

namespace Brent.Paper2
open Brent.PackedRank
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem aug_c4_cover : ∀ i : Fin 2257, checkCover (augmentedTrace .c4) i = true := by decide +kernel

end Brent.Paper2
