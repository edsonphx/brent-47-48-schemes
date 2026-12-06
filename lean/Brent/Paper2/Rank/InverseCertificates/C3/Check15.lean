import Brent.Paper2.Rank.InverseCertificates.C3.Check15Part00
import Brent.Paper2.Rank.InverseCertificates.C3.Check15Part01
import Brent.Paper2.Rank.InverseCertificates.C3.Check15Part02
import Brent.Paper2.Rank.InverseCertificates.C3.Check15Part03
import Brent.Paper2.Rank.InverseCertificates.C3.Check15Part04
import Brent.Paper2.Rank.InverseCertificates.C3.Check15Part05
import Brent.Paper2.Rank.InverseCertificates.C3.Check15Part06
import Brent.Paper2.Rank.InverseCertificates.C3.Check15Part07
import Brent.Paper2.Rank.InverseCertificates.C3.Check15Part08
import Brent.Paper2.Rank.InverseCertificates.C3.Check15Part09
import Brent.Paper2.Rank.InverseCertificates.C3.Check15Part10
import Brent.Paper2.Rank.InverseCertificates.C3.Check15Part11
import Brent.Paper2.Rank.InverseCertificates.C3.Check15Part12
import Brent.Paper2.Rank.InverseCertificates.C3.Check15Part13
import Brent.Paper2.Rank.InverseCertificates.C3.Check15Part14
import Brent.Paper2.Rank.InverseCertificates.C3.Check15Part15

namespace Brent.Paper2.Rank.InverseCertificates.C3
open Brent.PackedRank Brent.PackedRank.RightInverse
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem checkedBlock15 : ∀ j : Fin 128,
    checkRow 2 (binaryOriginal .c3) witness (Fin.ofNat 2117 (1920+j.val)) = true := by
  apply RightInverse.all_of_blocks8 _ 16 (by decide)
  intro k
  fin_cases k
  · exact checkedBlock15Part00
  · exact checkedBlock15Part01
  · exact checkedBlock15Part02
  · exact checkedBlock15Part03
  · exact checkedBlock15Part04
  · exact checkedBlock15Part05
  · exact checkedBlock15Part06
  · exact checkedBlock15Part07
  · exact checkedBlock15Part08
  · exact checkedBlock15Part09
  · exact checkedBlock15Part10
  · exact checkedBlock15Part11
  · exact checkedBlock15Part12
  · exact checkedBlock15Part13
  · exact checkedBlock15Part14
  · exact checkedBlock15Part15

end Brent.Paper2.Rank.InverseCertificates.C3
