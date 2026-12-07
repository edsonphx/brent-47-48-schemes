import Brent.Paper2.JetCertificate.ReplayChecks.Block012
import Brent.Paper2.JetCertificate.ReplayChecks.Block013
import Brent.Paper2.JetCertificate.ReplayChecks.Block014
import Brent.Paper2.JetCertificate.ReplayChecks.Block015
import Brent.Paper2.JetCertificate.ReplayChecks.Block016
import Brent.Paper2.JetCertificate.ReplayChecks.Block017
import Brent.Paper2.JetCertificate.ReplayChecks.Block018
import Brent.Paper2.JetCertificate.ReplayChecks.Block019
import Brent.Paper2.JetCertificate.ReplayChecks.Block020
import Brent.Paper2.JetCertificate.ReplayChecks.Block021
import Brent.Paper2.JetCertificate.ReplayChecks.Block022
import Brent.Paper2.JetCertificate.ReplayChecks.Block023

namespace Brent.Paper2.JetCertificate
theorem checkedGroup01 (b : Fin 12) (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (32 * (12 + b.val) + i.val)) = true := by
  fin_cases b
  · exact checkedBlock012 i
  · exact checkedBlock013 i
  · exact checkedBlock014 i
  · exact checkedBlock015 i
  · exact checkedBlock016 i
  · exact checkedBlock017 i
  · exact checkedBlock018 i
  · exact checkedBlock019 i
  · exact checkedBlock020 i
  · exact checkedBlock021 i
  · exact checkedBlock022 i
  · exact checkedBlock023 i
end Brent.Paper2.JetCertificate
