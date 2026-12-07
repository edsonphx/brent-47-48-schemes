import Brent.Paper2.BinaryLift.DualCertificates.KM47.Check00
import Brent.Paper2.BinaryLift.DualCertificates.KM47.Check01
import Brent.Paper2.BinaryLift.DualCertificates.KM47.Check02
import Brent.Paper2.BinaryLift.DualCertificates.KM47.Check03
import Brent.Paper2.BinaryLift.DualCertificates.KM47.Check04
import Brent.Paper2.BinaryLift.DualCertificates.KM47.Check05
import Brent.Paper2.BinaryLift.DualCertificates.KM47.Check06
import Brent.Paper2.BinaryLift.DualCertificates.KM47.Check07
import Brent.Paper2.BinaryLift.DualCertificates.KM47.Check08
import Brent.Paper2.BinaryLift.DualCertificates.KM47.Check09
import Brent.Paper2.BinaryLift.DualCertificates.KM47.Check10
import Brent.Paper2.BinaryLift.DualCertificates.KM47.Check11
import Brent.Paper2.BinaryLift.DualCertificates.KM47.Check12
import Brent.Paper2.BinaryLift.DualCertificates.KM47.Check13
import Brent.Paper2.BinaryLift.DualCertificates.KM47.Check14
import Brent.Paper2.BinaryLift.DualCertificates.KM47.Check15
import Brent.Paper2.BinaryLift.DualCertificates.KM47.Check16
import Brent.Paper2.BinaryLift.DualCertificates.KM47.Check17

namespace Brent.Paper2.BinaryLift.DualCertificates.KM47
open Brent.PackedRank Brent.PackedRank.RightInverse
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem checked : ∀ i, dualCheck .km47 mask i = true := by
  apply RightInverse.all_of_blocks128 _ 18 (by decide)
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
  · exact checkedBlock17

end Brent.Paper2.BinaryLift.DualCertificates.KM47
