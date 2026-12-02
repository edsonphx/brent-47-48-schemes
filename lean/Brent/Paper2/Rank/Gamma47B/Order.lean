import Brent.Paper2.Rank.Base

namespace Brent.Paper2
open Brent.PackedRank
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem gamma47B_order_checked : ∀ i : Fin 2116, checkOrder (binaryTrace .gamma47B) i = true := by decide +kernel

end Brent.Paper2
