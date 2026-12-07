import Brent.Paper2.JetCertificate.ReplayChecks.Block048
import Brent.Paper2.JetCertificate.ReplayChecks.Block049
import Brent.Paper2.JetCertificate.ReplayChecks.Block050
import Brent.Paper2.JetCertificate.ReplayChecks.Block051
import Brent.Paper2.JetCertificate.ReplayChecks.Block052
import Brent.Paper2.JetCertificate.ReplayChecks.Block053
import Brent.Paper2.JetCertificate.ReplayChecks.Block054
import Brent.Paper2.JetCertificate.ReplayChecks.Block055
import Brent.Paper2.JetCertificate.ReplayChecks.Block056
import Brent.Paper2.JetCertificate.ReplayChecks.Block057
import Brent.Paper2.JetCertificate.ReplayChecks.Block058
import Brent.Paper2.JetCertificate.ReplayChecks.Block059

namespace Brent.Paper2.JetCertificate
theorem checkedGroup04 (b : Fin 12) (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (32 * (48 + b.val) + i.val)) = true := by
  fin_cases b
  · exact checkedBlock048 i
  · exact checkedBlock049 i
  · exact checkedBlock050 i
  · exact checkedBlock051 i
  · exact checkedBlock052 i
  · exact checkedBlock053 i
  · exact checkedBlock054 i
  · exact checkedBlock055 i
  · exact checkedBlock056 i
  · exact checkedBlock057 i
  · exact checkedBlock058 i
  · exact checkedBlock059 i
end Brent.Paper2.JetCertificate
