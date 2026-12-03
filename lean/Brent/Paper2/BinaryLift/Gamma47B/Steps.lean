import Brent.Paper2.BinaryLift.Base

namespace Brent.Paper2
open Brent.PackedRank
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem aug_gamma47B_steps : ∀ i : Fin 2257, checkStep 2 (augmentedOriginal .gamma47B) (augmentedTrace .gamma47B) i = true := by decide +kernel

end Brent.Paper2
