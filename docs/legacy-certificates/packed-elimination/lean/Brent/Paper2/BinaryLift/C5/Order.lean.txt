import Brent.Paper2.BinaryLift.Metadata
import Brent.Paper2.Rank.C5.Order

namespace Brent.Paper2
open Brent.PackedRank
open Brent.Paper2.BinaryLiftWitness
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem left_neighbour : (delta .c5).pivot < (binaryTrace .c5).pivot (1544 : Fin 2117) := by
  decide +kernel

private theorem right_neighbour : (binaryTrace .c5).pivot (1545 : Fin 2117) < (delta .c5).pivot := by
  decide +kernel

theorem aug_c5_order : ∀ i : Fin 2117, checkOrder (augmentedTrace .c5) i = true := by
  exact order_of_insert (binaryTrace .c5) (delta .c5) (by decide) (by decide) c5_order_checked left_neighbour right_neighbour

end Brent.Paper2
