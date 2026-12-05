import Brent.Paper2.BinaryLift.Metadata
import Brent.Paper2.Rank.KM47.Pivots

namespace Brent.Paper2
open Brent.PackedRank
open Brent.Paper2.BinaryLiftWitness
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem inserted_pivot : checkPivot 2 (augmentedTrace .km47) (1648 : Fin 2118) = true := by
  decide +kernel

theorem aug_km47_pivot : ∀ i : Fin 2118, checkPivot 2 (augmentedTrace .km47) i = true := by
  exact pivots_of_insert (binaryTrace .km47) (delta .km47) (by decide) km47_pivots_checked inserted_pivot

end Brent.Paper2
