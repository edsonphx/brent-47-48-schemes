import Brent.Paper2.JetCertificate.ReplayChecks.Block024
import Brent.Paper2.JetCertificate.ReplayChecks.Block025
import Brent.Paper2.JetCertificate.ReplayChecks.Block026
import Brent.Paper2.JetCertificate.ReplayChecks.Block027
import Brent.Paper2.JetCertificate.ReplayChecks.Block028
import Brent.Paper2.JetCertificate.ReplayChecks.Block029
import Brent.Paper2.JetCertificate.ReplayChecks.Block030
import Brent.Paper2.JetCertificate.ReplayChecks.Block031
import Brent.Paper2.JetCertificate.ReplayChecks.Block032
import Brent.Paper2.JetCertificate.ReplayChecks.Block033
import Brent.Paper2.JetCertificate.ReplayChecks.Block034
import Brent.Paper2.JetCertificate.ReplayChecks.Block035

namespace Brent.Paper2.JetCertificate
theorem checkedGroup02 (b : Fin 12) (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (32 * (24 + b.val) + i.val)) = true := by
  fin_cases b
  · exact checkedBlock024 i
  · exact checkedBlock025 i
  · exact checkedBlock026 i
  · exact checkedBlock027 i
  · exact checkedBlock028 i
  · exact checkedBlock029 i
  · exact checkedBlock030 i
  · exact checkedBlock031 i
  · exact checkedBlock032 i
  · exact checkedBlock033 i
  · exact checkedBlock034 i
  · exact checkedBlock035 i
end Brent.Paper2.JetCertificate
