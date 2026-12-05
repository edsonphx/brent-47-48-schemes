import Brent.Paper2.JetCertificate.ReplayChecks.Block084
import Brent.Paper2.JetCertificate.ReplayChecks.Block085
import Brent.Paper2.JetCertificate.ReplayChecks.Block086
import Brent.Paper2.JetCertificate.ReplayChecks.Block087
import Brent.Paper2.JetCertificate.ReplayChecks.Block088
import Brent.Paper2.JetCertificate.ReplayChecks.Block089
import Brent.Paper2.JetCertificate.ReplayChecks.Block090
import Brent.Paper2.JetCertificate.ReplayChecks.Block091
import Brent.Paper2.JetCertificate.ReplayChecks.Block092
import Brent.Paper2.JetCertificate.ReplayChecks.Block093
import Brent.Paper2.JetCertificate.ReplayChecks.Block094
import Brent.Paper2.JetCertificate.ReplayChecks.Block095

namespace Brent.Paper2.JetCertificate
theorem checkedGroup07 (b : Fin 12) (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (32 * (84 + b.val) + i.val)) = true := by
  fin_cases b
  · exact checkedBlock084 i
  · exact checkedBlock085 i
  · exact checkedBlock086 i
  · exact checkedBlock087 i
  · exact checkedBlock088 i
  · exact checkedBlock089 i
  · exact checkedBlock090 i
  · exact checkedBlock091 i
  · exact checkedBlock092 i
  · exact checkedBlock093 i
  · exact checkedBlock094 i
  · exact checkedBlock095 i
end Brent.Paper2.JetCertificate
