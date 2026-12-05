import Brent.Paper2.BinaryLift.Base
import Brent.Paper2.Rank.KM47.Steps

namespace Brent.Paper2
open Brent.PackedRank
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem last_step : checkStep 2 (augmentedOriginal .km47)
    (augmentedTrace .km47) (Fin.last 2256) = true := by decide +kernel

theorem aug_km47_steps : ∀ i : Fin 2257, checkStep 2 (augmentedOriginal .km47) (augmentedTrace .km47) i = true :=
  augmentedSteps_of_last .km47 km47_step_checked last_step

end Brent.Paper2
