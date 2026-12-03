import Brent.Paper2.BinaryLift.Base

namespace Brent.Paper2
open Brent.PackedRank
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem aug_km47_steps : ∀ i : Fin 2257, checkStep 2 (augmentedOriginal .km47) (augmentedTrace .km47) i = true := by decide +kernel

end Brent.Paper2
