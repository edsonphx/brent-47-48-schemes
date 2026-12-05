import Brent.Paper2.BinaryLift.Metadata
import Brent.Paper2.Rank.Gamma47B.Pivots

namespace Brent.Paper2
open Brent.PackedRank
open Brent.Paper2.BinaryLiftWitness
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem inserted_pivot : checkPivot 2 (augmentedTrace .gamma47B) (1590 : Fin 2118) = true := by
  decide +kernel

theorem aug_gamma47B_pivot : ∀ i : Fin 2118, checkPivot 2 (augmentedTrace .gamma47B) i = true := by
  exact pivots_of_insert (binaryTrace .gamma47B) (delta .gamma47B) (by decide) gamma47B_pivots_checked inserted_pivot

end Brent.Paper2
