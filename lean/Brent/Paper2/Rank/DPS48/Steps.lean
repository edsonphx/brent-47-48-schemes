import Brent.Paper2.Rank.Base

namespace Brent.Paper2
open Brent.PackedRank
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem dps48_step_checked : ∀ i : Fin 2304, checkStep 3 dpsOriginal dpsTrace i = true := by decide +kernel

end Brent.Paper2
