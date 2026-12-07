import Brent.Paper2.Rank.InverseCertificates.DPS48.Check00
import Brent.Paper2.Rank.InverseCertificates.DPS48.Check01
import Brent.Paper2.Rank.InverseCertificates.DPS48.Check02
import Brent.Paper2.Rank.InverseCertificates.DPS48.Check03
import Brent.Paper2.Rank.InverseCertificates.DPS48.Check04
import Brent.Paper2.Rank.InverseCertificates.DPS48.Check05
import Brent.Paper2.Rank.InverseCertificates.DPS48.Check06
import Brent.Paper2.Rank.InverseCertificates.DPS48.Check07
import Brent.Paper2.Rank.InverseCertificates.DPS48.Check08
import Brent.Paper2.Rank.InverseCertificates.DPS48.Check09
import Brent.Paper2.Rank.InverseCertificates.DPS48.Check10
import Brent.Paper2.Rank.InverseCertificates.DPS48.Check11
import Brent.Paper2.Rank.InverseCertificates.DPS48.Check12
import Brent.Paper2.Rank.InverseCertificates.DPS48.Check13
import Brent.Paper2.Rank.InverseCertificates.DPS48.Check14
import Brent.Paper2.Rank.InverseCertificates.DPS48.Check15
import Brent.Paper2.Rank.InverseCertificates.DPS48.Check16

namespace Brent.Paper2.Rank.InverseCertificates.DPS48
open Brent.PackedRank Brent.PackedRank.RightInverse
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem checked : ∀ i, checkRow 3 dpsOriginal witness i = true := by
  apply RightInverse.all_of_blocks128 _ 17 (by decide)
  intro b
  fin_cases b
  · exact checkedBlock0
  · exact checkedBlock1
  · exact checkedBlock2
  · exact checkedBlock3
  · exact checkedBlock4
  · exact checkedBlock5
  · exact checkedBlock6
  · exact checkedBlock7
  · exact checkedBlock8
  · exact checkedBlock9
  · exact checkedBlock10
  · exact checkedBlock11
  · exact checkedBlock12
  · exact checkedBlock13
  · exact checkedBlock14
  · exact checkedBlock15
  · exact checkedBlock16

theorem rank_lower :
    2153 ≤ Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (Set.range
      (fun i : Fin 2304 => SparseRow.decode (K := ZMod 3)
        (fun e : EquationIndex Vertex => (equationNumber e).val) (dpsOriginal i)))) :=
  RightInverse.rank_lower (p := 3) (by decide) equationNumber dpsOriginal witness checked

end Brent.Paper2.Rank.InverseCertificates.DPS48
