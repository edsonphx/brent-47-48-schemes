import Brent.Paper2.JetCertificate.ReplayChecks.Block132
import Brent.Paper2.JetCertificate.ReplayChecks.Block133
import Brent.Paper2.JetCertificate.ReplayChecks.Block134
import Brent.Paper2.JetCertificate.ReplayChecks.Block135
import Brent.Paper2.JetCertificate.ReplayChecks.Block136
import Brent.Paper2.JetCertificate.ReplayChecks.Block137
import Brent.Paper2.JetCertificate.ReplayChecks.Block138
import Brent.Paper2.JetCertificate.ReplayChecks.Block139
import Brent.Paper2.JetCertificate.ReplayChecks.Block140
import Brent.Paper2.JetCertificate.ReplayChecks.Block141
import Brent.Paper2.JetCertificate.ReplayChecks.Block142
import Brent.Paper2.JetCertificate.ReplayChecks.Block143

namespace Brent.Paper2.JetCertificate
theorem checkedGroup11 (b : Fin 12) (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (32 * (132 + b.val) + i.val)) = true := by
  fin_cases b
  · exact checkedBlock132 i
  · exact checkedBlock133 i
  · exact checkedBlock134 i
  · exact checkedBlock135 i
  · exact checkedBlock136 i
  · exact checkedBlock137 i
  · exact checkedBlock138 i
  · exact checkedBlock139 i
  · exact checkedBlock140 i
  · exact checkedBlock141 i
  · exact checkedBlock142 i
  · exact checkedBlock143 i
end Brent.Paper2.JetCertificate
