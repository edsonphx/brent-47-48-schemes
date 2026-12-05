import Brent.Paper2.BinaryLift.Base
import Brent.Paper2.Rank.C4.Steps

namespace Brent.Paper2
open Brent.PackedRank
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem last_step : checkStep 2 (augmentedOriginal .c4)
    (augmentedTrace .c4) (Fin.last 2256) = true := by decide +kernel

theorem aug_c4_steps : ∀ i : Fin 2257, checkStep 2 (augmentedOriginal .c4) (augmentedTrace .c4) i = true :=
  augmentedSteps_of_last .c4 c4_step_checked last_step

end Brent.Paper2
