import Brent.Paper2.Archive.Ambient.Certificates.Flatten2.Bridge
import Brent.Paper2.Archive.Ambient.Certificates.Flatten2.Row00
import Brent.Paper2.Archive.Ambient.Certificates.Flatten2.Row01
import Brent.Paper2.Archive.Ambient.Certificates.Flatten2.Row02
import Brent.Paper2.Archive.Ambient.Certificates.Flatten2.Row03
import Brent.Paper2.Archive.Ambient.Certificates.Flatten2.Row04
import Brent.Paper2.Archive.Ambient.Certificates.Flatten2.Row05
import Brent.Paper2.Archive.Ambient.Certificates.Flatten2.Row06
import Brent.Paper2.Archive.Ambient.Certificates.Flatten2.Row07
import Brent.Paper2.Archive.Ambient.Certificates.Flatten2.Row08
import Brent.Paper2.Archive.Ambient.Certificates.Flatten2.Row09
import Brent.Paper2.Archive.Ambient.Certificates.Flatten2.Row10
import Brent.Paper2.Archive.Ambient.Certificates.Flatten2.Row11
import Brent.Paper2.Archive.Ambient.Certificates.Flatten2.Row12
import Brent.Paper2.Archive.Ambient.Certificates.Flatten2.Row13
import Brent.Paper2.Archive.Ambient.Certificates.Flatten2.Row14
import Brent.Paper2.Archive.Ambient.Certificates.Flatten2.Row15

namespace Brent.Paper2.Archive.AmbientChart

/-! Complete mode-2 flattening verification from shared exact residual
certificates. The original Boolean checker and all 4,096 coordinates
are preserved. Pivot rows follow structurally from conditional Boolean
completeness and literal residual key chains; the other rows use closed
kernel checks. The assembly does no residual computation. -/

theorem flatten2_checks (i j k : Fin 16) : flattenCheck 2 i j k=true := by
  rw [← Certificates.flatten2Check_eq]
  fin_cases k
  · exact Certificates.Mode2.row00_checks i j
  · exact Certificates.Mode2.row01_checks i j
  · exact Certificates.Mode2.row02_checks i j
  · exact Certificates.Mode2.row03_checks i j
  · exact Certificates.Mode2.row04_checks i j
  · exact Certificates.Mode2.row05_checks i j
  · exact Certificates.Mode2.row06_checks i j
  · exact Certificates.Mode2.row07_checks i j
  · exact Certificates.Mode2.row08_checks i j
  · exact Certificates.Mode2.row09_checks i j
  · exact Certificates.Mode2.row10_checks i j
  · exact Certificates.Mode2.row11_checks i j
  · exact Certificates.Mode2.row12_checks i j
  · exact Certificates.Mode2.row13_checks i j
  · exact Certificates.Mode2.row14_checks i j
  · exact Certificates.Mode2.row15_checks i j

end Brent.Paper2.Archive.AmbientChart
