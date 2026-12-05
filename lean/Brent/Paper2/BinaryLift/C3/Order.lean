import Brent.Paper2.BinaryLift.Metadata
import Brent.Paper2.Rank.C3.Order

namespace Brent.Paper2
open Brent.PackedRank
open Brent.Paper2.BinaryLiftWitness
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem left_neighbour : (delta .c3).pivot < (binaryTrace .c3).pivot (1644 : Fin 2117) := by
  decide +kernel

private theorem right_neighbour : (binaryTrace .c3).pivot (1645 : Fin 2117) < (delta .c3).pivot := by
  decide +kernel

theorem aug_c3_order : ∀ i : Fin 2117, checkOrder (augmentedTrace .c3) i = true := by
  exact order_of_insert (binaryTrace .c3) (delta .c3) (by decide) (by decide) c3_order_checked left_neighbour right_neighbour

end Brent.Paper2
