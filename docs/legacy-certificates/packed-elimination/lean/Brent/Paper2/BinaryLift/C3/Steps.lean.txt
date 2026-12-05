import Brent.Paper2.BinaryLift.Base
import Brent.Paper2.Rank.C3.Steps

namespace Brent.Paper2
open Brent.PackedRank
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem last_step : checkStep 2 (augmentedOriginal .c3)
    (augmentedTrace .c3) (Fin.last 2256) = true := by decide +kernel

theorem aug_c3_steps : ∀ i : Fin 2257, checkStep 2 (augmentedOriginal .c3) (augmentedTrace .c3) i = true :=
  augmentedSteps_of_last .c3 c3_step_checked last_step

end Brent.Paper2
