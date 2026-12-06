import Brent.Paper2.BinaryLift.Base
import Brent.Paper2.Rank.Gamma47B.Steps

namespace Brent.Paper2
open Brent.PackedRank
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem last_step : checkStep 2 (augmentedOriginal .gamma47B)
    (augmentedTrace .gamma47B) (Fin.last 2256) = true := by decide +kernel

theorem aug_gamma47B_steps : ∀ i : Fin 2257, checkStep 2 (augmentedOriginal .gamma47B) (augmentedTrace .gamma47B) i = true :=
  augmentedSteps_of_last .gamma47B gamma47B_step_checked last_step

end Brent.Paper2
