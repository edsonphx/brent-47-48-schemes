import Brent.Paper2.BinaryLift.Metadata
import Brent.Paper2.Rank.AT47.Cover

namespace Brent.Paper2
open Brent.PackedRank
open Brent.Paper2.BinaryLiftWitness
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem aug_at47_cover : ∀ i : Fin 2257, checkCover (augmentedTrace .at47) i = true := by
  exact cover_of_insert (binaryTrace .at47) (delta .at47) (by decide) at47_cover_checked

end Brent.Paper2
