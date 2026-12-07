import Brent.Paper2.JetCertificate.ReplayChecks.Block108
import Brent.Paper2.JetCertificate.ReplayChecks.Block109
import Brent.Paper2.JetCertificate.ReplayChecks.Block110
import Brent.Paper2.JetCertificate.ReplayChecks.Block111
import Brent.Paper2.JetCertificate.ReplayChecks.Block112
import Brent.Paper2.JetCertificate.ReplayChecks.Block113
import Brent.Paper2.JetCertificate.ReplayChecks.Block114
import Brent.Paper2.JetCertificate.ReplayChecks.Block115
import Brent.Paper2.JetCertificate.ReplayChecks.Block116
import Brent.Paper2.JetCertificate.ReplayChecks.Block117
import Brent.Paper2.JetCertificate.ReplayChecks.Block118
import Brent.Paper2.JetCertificate.ReplayChecks.Block119

namespace Brent.Paper2.JetCertificate
theorem checkedGroup09 (b : Fin 12) (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (32 * (108 + b.val) + i.val)) = true := by
  fin_cases b
  · exact checkedBlock108 i
  · exact checkedBlock109 i
  · exact checkedBlock110 i
  · exact checkedBlock111 i
  · exact checkedBlock112 i
  · exact checkedBlock113 i
  · exact checkedBlock114 i
  · exact checkedBlock115 i
  · exact checkedBlock116 i
  · exact checkedBlock117 i
  · exact checkedBlock118 i
  · exact checkedBlock119 i
end Brent.Paper2.JetCertificate
