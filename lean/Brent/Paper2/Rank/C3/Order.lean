import Brent.Paper2.Rank.Base

namespace Brent.Paper2
open Brent.PackedRank
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem c3_order_checked : ∀ i : Fin 2116, checkOrder (binaryTrace .c3) i = true := by decide +kernel

end Brent.Paper2
