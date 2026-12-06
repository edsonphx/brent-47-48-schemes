import Brent.Paper2.BinaryLift.Metadata
import Brent.Paper2.Rank.C3.Cover

namespace Brent.Paper2
open Brent.PackedRank
open Brent.Paper2.BinaryLiftWitness
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem aug_c3_cover : ∀ i : Fin 2257, checkCover (augmentedTrace .c3) i = true := by
  exact cover_of_insert (binaryTrace .c3) (delta .c3) (by decide) c3_cover_checked

end Brent.Paper2
