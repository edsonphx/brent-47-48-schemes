import Brent.Paper2.JetCertificate.ReplayChecks.Block096
import Brent.Paper2.JetCertificate.ReplayChecks.Block097
import Brent.Paper2.JetCertificate.ReplayChecks.Block098
import Brent.Paper2.JetCertificate.ReplayChecks.Block099
import Brent.Paper2.JetCertificate.ReplayChecks.Block100
import Brent.Paper2.JetCertificate.ReplayChecks.Block101
import Brent.Paper2.JetCertificate.ReplayChecks.Block102
import Brent.Paper2.JetCertificate.ReplayChecks.Block103
import Brent.Paper2.JetCertificate.ReplayChecks.Block104
import Brent.Paper2.JetCertificate.ReplayChecks.Block105
import Brent.Paper2.JetCertificate.ReplayChecks.Block106
import Brent.Paper2.JetCertificate.ReplayChecks.Block107

namespace Brent.Paper2.JetCertificate
theorem checkedGroup08 (b : Fin 12) (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (32 * (96 + b.val) + i.val)) = true := by
  fin_cases b
  · exact checkedBlock096 i
  · exact checkedBlock097 i
  · exact checkedBlock098 i
  · exact checkedBlock099 i
  · exact checkedBlock100 i
  · exact checkedBlock101 i
  · exact checkedBlock102 i
  · exact checkedBlock103 i
  · exact checkedBlock104 i
  · exact checkedBlock105 i
  · exact checkedBlock106 i
  · exact checkedBlock107 i
end Brent.Paper2.JetCertificate
