import Brent.Paper2.Jetrix.ReplayChecks.Block144
import Brent.Paper2.Jetrix.ReplayChecks.Block145
import Brent.Paper2.Jetrix.ReplayChecks.Block146
import Brent.Paper2.Jetrix.ReplayChecks.Block147
import Brent.Paper2.Jetrix.ReplayChecks.Block148
import Brent.Paper2.Jetrix.ReplayChecks.Block149
import Brent.Paper2.Jetrix.ReplayChecks.Block150
import Brent.Paper2.Jetrix.ReplayChecks.Block151
import Brent.Paper2.Jetrix.ReplayChecks.Block152
import Brent.Paper2.Jetrix.ReplayChecks.Block153
import Brent.Paper2.Jetrix.ReplayChecks.Block154
import Brent.Paper2.Jetrix.ReplayChecks.Block155

namespace Brent.Paper2.Jetrix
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
end Brent.Paper2.Jetrix
