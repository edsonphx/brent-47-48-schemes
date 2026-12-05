import Brent.Paper2.Jetrix.ReplayChecks.Block036
import Brent.Paper2.Jetrix.ReplayChecks.Block037
import Brent.Paper2.Jetrix.ReplayChecks.Block038
import Brent.Paper2.Jetrix.ReplayChecks.Block039
import Brent.Paper2.Jetrix.ReplayChecks.Block040
import Brent.Paper2.Jetrix.ReplayChecks.Block041
import Brent.Paper2.Jetrix.ReplayChecks.Block042
import Brent.Paper2.Jetrix.ReplayChecks.Block043
import Brent.Paper2.Jetrix.ReplayChecks.Block044
import Brent.Paper2.Jetrix.ReplayChecks.Block045
import Brent.Paper2.Jetrix.ReplayChecks.Block046
import Brent.Paper2.Jetrix.ReplayChecks.Block047

namespace Brent.Paper2.Jetrix
theorem checkedGroup03 (b : Fin 12) (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (32 * (36 + b.val) + i.val)) = true := by
  fin_cases b
  · exact checkedBlock036 i
  · exact checkedBlock037 i
  · exact checkedBlock038 i
  · exact checkedBlock039 i
  · exact checkedBlock040 i
  · exact checkedBlock041 i
  · exact checkedBlock042 i
  · exact checkedBlock043 i
  · exact checkedBlock044 i
  · exact checkedBlock045 i
  · exact checkedBlock046 i
  · exact checkedBlock047 i
end Brent.Paper2.Jetrix
