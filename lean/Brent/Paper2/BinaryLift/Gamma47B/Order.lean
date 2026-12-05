import Brent.Paper2.BinaryLift.Metadata
import Brent.Paper2.Rank.Gamma47B.Order

namespace Brent.Paper2
open Brent.PackedRank
open Brent.Paper2.BinaryLiftWitness
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem left_neighbour : (delta .gamma47B).pivot < (binaryTrace .gamma47B).pivot (1589 : Fin 2117) := by
  decide +kernel

private theorem right_neighbour : (binaryTrace .gamma47B).pivot (1590 : Fin 2117) < (delta .gamma47B).pivot := by
  decide +kernel

theorem aug_gamma47B_order : ∀ i : Fin 2117, checkOrder (augmentedTrace .gamma47B) i = true := by
  exact order_of_insert (binaryTrace .gamma47B) (delta .gamma47B) (by decide) (by decide) gamma47B_order_checked left_neighbour right_neighbour

end Brent.Paper2
