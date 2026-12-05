import Brent.Paper2.JetCertificate.ReplayChecks.Block060
import Brent.Paper2.JetCertificate.ReplayChecks.Block061
import Brent.Paper2.JetCertificate.ReplayChecks.Block062
import Brent.Paper2.JetCertificate.ReplayChecks.Block063
import Brent.Paper2.JetCertificate.ReplayChecks.Block064
import Brent.Paper2.JetCertificate.ReplayChecks.Block065
import Brent.Paper2.JetCertificate.ReplayChecks.Block066
import Brent.Paper2.JetCertificate.ReplayChecks.Block067
import Brent.Paper2.JetCertificate.ReplayChecks.Block068
import Brent.Paper2.JetCertificate.ReplayChecks.Block069
import Brent.Paper2.JetCertificate.ReplayChecks.Block070
import Brent.Paper2.JetCertificate.ReplayChecks.Block071

namespace Brent.Paper2.JetCertificate
theorem checkedGroup05 (b : Fin 12) (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (32 * (60 + b.val) + i.val)) = true := by
  fin_cases b
  · exact checkedBlock060 i
  · exact checkedBlock061 i
  · exact checkedBlock062 i
  · exact checkedBlock063 i
  · exact checkedBlock064 i
  · exact checkedBlock065 i
  · exact checkedBlock066 i
  · exact checkedBlock067 i
  · exact checkedBlock068 i
  · exact checkedBlock069 i
  · exact checkedBlock070 i
  · exact checkedBlock071 i
end Brent.Paper2.JetCertificate
