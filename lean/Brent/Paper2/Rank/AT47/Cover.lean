import Brent.Paper2.Rank.Base

namespace Brent.Paper2
open Brent.PackedRank
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem at47_cover_checked : ∀ i : Fin 2256, checkCover (binaryTrace .at47) i = true := by decide +kernel

end Brent.Paper2
