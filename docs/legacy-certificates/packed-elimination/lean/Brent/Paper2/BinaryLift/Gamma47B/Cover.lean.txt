import Brent.Paper2.BinaryLift.Metadata
import Brent.Paper2.Rank.Gamma47B.Cover

namespace Brent.Paper2
open Brent.PackedRank
open Brent.Paper2.BinaryLiftWitness
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem aug_gamma47B_cover : ∀ i : Fin 2257, checkCover (augmentedTrace .gamma47B) i = true := by
  exact cover_of_insert (binaryTrace .gamma47B) (delta .gamma47B) (by decide) gamma47B_cover_checked

end Brent.Paper2
