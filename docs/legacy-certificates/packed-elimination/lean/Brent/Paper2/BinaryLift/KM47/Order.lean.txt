import Brent.Paper2.BinaryLift.Metadata
import Brent.Paper2.Rank.KM47.Order

namespace Brent.Paper2
open Brent.PackedRank
open Brent.Paper2.BinaryLiftWitness
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem left_neighbour : (delta .km47).pivot < (binaryTrace .km47).pivot (1647 : Fin 2117) := by
  decide +kernel

private theorem right_neighbour : (binaryTrace .km47).pivot (1648 : Fin 2117) < (delta .km47).pivot := by
  decide +kernel

theorem aug_km47_order : ∀ i : Fin 2117, checkOrder (augmentedTrace .km47) i = true := by
  exact order_of_insert (binaryTrace .km47) (delta .km47) (by decide) (by decide) km47_order_checked left_neighbour right_neighbour

end Brent.Paper2
