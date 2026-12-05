import Brent.Paper2.Rank.InverseCertificates.Gamma47B.Check00
import Brent.Paper2.Rank.InverseCertificates.Gamma47B.Check01
import Brent.Paper2.Rank.InverseCertificates.Gamma47B.Check02
import Brent.Paper2.Rank.InverseCertificates.Gamma47B.Check03
import Brent.Paper2.Rank.InverseCertificates.Gamma47B.Check04
import Brent.Paper2.Rank.InverseCertificates.Gamma47B.Check05
import Brent.Paper2.Rank.InverseCertificates.Gamma47B.Check06
import Brent.Paper2.Rank.InverseCertificates.Gamma47B.Check07
import Brent.Paper2.Rank.InverseCertificates.Gamma47B.Check08
import Brent.Paper2.Rank.InverseCertificates.Gamma47B.Check09
import Brent.Paper2.Rank.InverseCertificates.Gamma47B.Check10
import Brent.Paper2.Rank.InverseCertificates.Gamma47B.Check11
import Brent.Paper2.Rank.InverseCertificates.Gamma47B.Check12
import Brent.Paper2.Rank.InverseCertificates.Gamma47B.Check13
import Brent.Paper2.Rank.InverseCertificates.Gamma47B.Check14
import Brent.Paper2.Rank.InverseCertificates.Gamma47B.Check15
import Brent.Paper2.Rank.InverseCertificates.Gamma47B.Check16

namespace Brent.Paper2.Rank.InverseCertificates.Gamma47B
open Brent.PackedRank Brent.PackedRank.RightInverse
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem checked : ∀ i, checkRow 2 (binaryOriginal .gamma47B) witness i = true := by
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
    2117 ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range
      (fun i : Fin 2256 => SparseRow.decode (K := ZMod 2)
        (fun e : EquationIndex Vertex => (equationNumber e).val) ((binaryOriginal .gamma47B) i)))) :=
  RightInverse.rank_lower (p := 2) (by decide) equationNumber (binaryOriginal .gamma47B) witness checked

end Brent.Paper2.Rank.InverseCertificates.Gamma47B
