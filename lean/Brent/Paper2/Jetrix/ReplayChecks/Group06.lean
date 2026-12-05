import Brent.Paper2.Jetrix.ReplayChecks.Block072
import Brent.Paper2.Jetrix.ReplayChecks.Block073
import Brent.Paper2.Jetrix.ReplayChecks.Block074
import Brent.Paper2.Jetrix.ReplayChecks.Block075
import Brent.Paper2.Jetrix.ReplayChecks.Block076
import Brent.Paper2.Jetrix.ReplayChecks.Block077
import Brent.Paper2.Jetrix.ReplayChecks.Block078
import Brent.Paper2.Jetrix.ReplayChecks.Block079
import Brent.Paper2.Jetrix.ReplayChecks.Block080
import Brent.Paper2.Jetrix.ReplayChecks.Block081
import Brent.Paper2.Jetrix.ReplayChecks.Block082
import Brent.Paper2.Jetrix.ReplayChecks.Block083

namespace Brent.Paper2.Jetrix
theorem checkedGroup06 (b : Fin 12) (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (32 * (72 + b.val) + i.val)) = true := by
  fin_cases b
  · exact checkedBlock072 i
  · exact checkedBlock073 i
  · exact checkedBlock074 i
  · exact checkedBlock075 i
  · exact checkedBlock076 i
  · exact checkedBlock077 i
  · exact checkedBlock078 i
  · exact checkedBlock079 i
  · exact checkedBlock080 i
  · exact checkedBlock081 i
  · exact checkedBlock082 i
  · exact checkedBlock083 i
end Brent.Paper2.Jetrix
