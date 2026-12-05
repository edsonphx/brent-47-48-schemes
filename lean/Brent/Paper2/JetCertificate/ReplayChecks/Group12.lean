import Brent.Paper2.JetCertificate.ReplayChecks.Block144
import Brent.Paper2.JetCertificate.ReplayChecks.Block145
import Brent.Paper2.JetCertificate.ReplayChecks.Block146
import Brent.Paper2.JetCertificate.ReplayChecks.Block147
import Brent.Paper2.JetCertificate.ReplayChecks.Block148
import Brent.Paper2.JetCertificate.ReplayChecks.Block149
import Brent.Paper2.JetCertificate.ReplayChecks.Block150
import Brent.Paper2.JetCertificate.ReplayChecks.Block151
import Brent.Paper2.JetCertificate.ReplayChecks.Block152
import Brent.Paper2.JetCertificate.ReplayChecks.Block153
import Brent.Paper2.JetCertificate.ReplayChecks.Block154
import Brent.Paper2.JetCertificate.ReplayChecks.Block155

namespace Brent.Paper2.JetCertificate
theorem checkedGroup12 (b : Fin 12) (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (32 * (144 + b.val) + i.val)) = true := by
  fin_cases b
  · exact checkedBlock144 i
  · exact checkedBlock145 i
  · exact checkedBlock146 i
  · exact checkedBlock147 i
  · exact checkedBlock148 i
  · exact checkedBlock149 i
  · exact checkedBlock150 i
  · exact checkedBlock151 i
  · exact checkedBlock152 i
  · exact checkedBlock153 i
  · exact checkedBlock154 i
  · exact checkedBlock155 i
end Brent.Paper2.JetCertificate
