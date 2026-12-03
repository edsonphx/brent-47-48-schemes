import Brent.Paper2.Rank.Base

namespace Brent.Paper2
open Brent.PackedRank
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem c5_cover_checked : ∀ i : Fin 2256, checkCover (binaryTrace .c5) i = true := by decide +kernel

end Brent.Paper2
