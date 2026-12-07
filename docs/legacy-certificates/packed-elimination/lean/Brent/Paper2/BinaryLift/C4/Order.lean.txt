import Brent.Paper2.BinaryLift.Metadata
import Brent.Paper2.Rank.C4.Order

namespace Brent.Paper2
open Brent.PackedRank
open Brent.Paper2.BinaryLiftWitness
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem left_neighbour : (delta .c4).pivot < (binaryTrace .c4).pivot (1662 : Fin 2117) := by
  decide +kernel

private theorem right_neighbour : (binaryTrace .c4).pivot (1663 : Fin 2117) < (delta .c4).pivot := by
  decide +kernel

theorem aug_c4_order : ∀ i : Fin 2117, checkOrder (augmentedTrace .c4) i = true := by
  exact order_of_insert (binaryTrace .c4) (delta .c4) (by decide) (by decide) c4_order_checked left_neighbour right_neighbour

end Brent.Paper2
