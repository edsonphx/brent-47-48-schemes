import Brent.Paper2.Jetrix.ReplayChecks.Block000
import Brent.Paper2.Jetrix.ReplayChecks.Block001
import Brent.Paper2.Jetrix.ReplayChecks.Block002
import Brent.Paper2.Jetrix.ReplayChecks.Block003
import Brent.Paper2.Jetrix.ReplayChecks.Block004
import Brent.Paper2.Jetrix.ReplayChecks.Block005
import Brent.Paper2.Jetrix.ReplayChecks.Block006
import Brent.Paper2.Jetrix.ReplayChecks.Block007
import Brent.Paper2.Jetrix.ReplayChecks.Block008
import Brent.Paper2.Jetrix.ReplayChecks.Block009
import Brent.Paper2.Jetrix.ReplayChecks.Block010
import Brent.Paper2.Jetrix.ReplayChecks.Block011

namespace Brent.Paper2.Jetrix
theorem checkedGroup00 (b : Fin 12) (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (32 * (0 + b.val) + i.val)) = true := by
  fin_cases b
  · exact checkedBlock000 i
  · exact checkedBlock001 i
  · exact checkedBlock002 i
  · exact checkedBlock003 i
  · exact checkedBlock004 i
  · exact checkedBlock005 i
  · exact checkedBlock006 i
  · exact checkedBlock007 i
  · exact checkedBlock008 i
  · exact checkedBlock009 i
  · exact checkedBlock010 i
  · exact checkedBlock011 i
end Brent.Paper2.Jetrix
