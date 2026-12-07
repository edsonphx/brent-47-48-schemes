import Brent.Paper2.BinaryLift.Metadata
import Brent.Paper2.Rank.AT47.Order

namespace Brent.Paper2
open Brent.PackedRank
open Brent.Paper2.BinaryLiftWitness
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem left_neighbour : (delta .at47).pivot < (binaryTrace .at47).pivot (1566 : Fin 2117) := by
  decide +kernel

private theorem right_neighbour : (binaryTrace .at47).pivot (1567 : Fin 2117) < (delta .at47).pivot := by
  decide +kernel

theorem aug_at47_order : ∀ i : Fin 2117, checkOrder (augmentedTrace .at47) i = true := by
  exact order_of_insert (binaryTrace .at47) (delta .at47) (by decide) (by decide) at47_order_checked left_neighbour right_neighbour

end Brent.Paper2
