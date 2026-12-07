import Brent.Paper2.Rank.InverseCertificates.C3.Check14Part00
import Brent.Paper2.Rank.InverseCertificates.C3.Check14Part01
import Brent.Paper2.Rank.InverseCertificates.C3.Check14Part02
import Brent.Paper2.Rank.InverseCertificates.C3.Check14Part03
import Brent.Paper2.Rank.InverseCertificates.C3.Check14Part04
import Brent.Paper2.Rank.InverseCertificates.C3.Check14Part05
import Brent.Paper2.Rank.InverseCertificates.C3.Check14Part06
import Brent.Paper2.Rank.InverseCertificates.C3.Check14Part07
import Brent.Paper2.Rank.InverseCertificates.C3.Check14Part08
import Brent.Paper2.Rank.InverseCertificates.C3.Check14Part09
import Brent.Paper2.Rank.InverseCertificates.C3.Check14Part10
import Brent.Paper2.Rank.InverseCertificates.C3.Check14Part11
import Brent.Paper2.Rank.InverseCertificates.C3.Check14Part12
import Brent.Paper2.Rank.InverseCertificates.C3.Check14Part13
import Brent.Paper2.Rank.InverseCertificates.C3.Check14Part14
import Brent.Paper2.Rank.InverseCertificates.C3.Check14Part15

namespace Brent.Paper2.Rank.InverseCertificates.C3
open Brent.PackedRank Brent.PackedRank.RightInverse
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem checkedBlock14 : ∀ j : Fin 128,
    checkRow 2 (binaryOriginal .c3) witness (Fin.ofNat 2117 (1792+j.val)) = true := by
  apply RightInverse.all_of_blocks8 _ 16 (by decide)
  intro k
  fin_cases k
  · exact checkedBlock14Part00
  · exact checkedBlock14Part01
  · exact checkedBlock14Part02
  · exact checkedBlock14Part03
  · exact checkedBlock14Part04
  · exact checkedBlock14Part05
  · exact checkedBlock14Part06
  · exact checkedBlock14Part07
  · exact checkedBlock14Part08
  · exact checkedBlock14Part09
  · exact checkedBlock14Part10
  · exact checkedBlock14Part11
  · exact checkedBlock14Part12
  · exact checkedBlock14Part13
  · exact checkedBlock14Part14
  · exact checkedBlock14Part15

end Brent.Paper2.Rank.InverseCertificates.C3
