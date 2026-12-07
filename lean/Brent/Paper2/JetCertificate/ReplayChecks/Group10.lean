import Brent.Paper2.JetCertificate.ReplayChecks.Block120
import Brent.Paper2.JetCertificate.ReplayChecks.Block121
import Brent.Paper2.JetCertificate.ReplayChecks.Block122
import Brent.Paper2.JetCertificate.ReplayChecks.Block123
import Brent.Paper2.JetCertificate.ReplayChecks.Block124
import Brent.Paper2.JetCertificate.ReplayChecks.Block125
import Brent.Paper2.JetCertificate.ReplayChecks.Block126
import Brent.Paper2.JetCertificate.ReplayChecks.Block127
import Brent.Paper2.JetCertificate.ReplayChecks.Block128
import Brent.Paper2.JetCertificate.ReplayChecks.Block129
import Brent.Paper2.JetCertificate.ReplayChecks.Block130
import Brent.Paper2.JetCertificate.ReplayChecks.Block131

namespace Brent.Paper2.JetCertificate
theorem checkedGroup10 (b : Fin 12) (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (32 * (120 + b.val) + i.val)) = true := by
  fin_cases b
  · exact checkedBlock120 i
  · exact checkedBlock121 i
  · exact checkedBlock122 i
  · exact checkedBlock123 i
  · exact checkedBlock124 i
  · exact checkedBlock125 i
  · exact checkedBlock126 i
  · exact checkedBlock127 i
  · exact checkedBlock128 i
  · exact checkedBlock129 i
  · exact checkedBlock130 i
  · exact checkedBlock131 i
end Brent.Paper2.JetCertificate
