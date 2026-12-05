import Brent.Paper2.BinaryLift.Metadata
import Brent.Paper2.Rank.KM47.Cover

namespace Brent.Paper2
open Brent.PackedRank
open Brent.Paper2.BinaryLiftWitness
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem aug_km47_cover : ∀ i : Fin 2257, checkCover (augmentedTrace .km47) i = true := by
  exact cover_of_insert (binaryTrace .km47) (delta .km47) (by decide) km47_cover_checked

end Brent.Paper2
