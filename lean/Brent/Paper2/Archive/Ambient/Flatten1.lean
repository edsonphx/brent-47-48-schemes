import Brent.Paper2.Archive.Ambient.Flatten1.Row00
import Brent.Paper2.Archive.Ambient.Flatten1.Row01
import Brent.Paper2.Archive.Ambient.Flatten1.Row02
import Brent.Paper2.Archive.Ambient.Flatten1.Row03
import Brent.Paper2.Archive.Ambient.Flatten1.Row04
import Brent.Paper2.Archive.Ambient.Flatten1.Row05
import Brent.Paper2.Archive.Ambient.Flatten1.Row06
import Brent.Paper2.Archive.Ambient.Flatten1.Row07
import Brent.Paper2.Archive.Ambient.Flatten1.Row08
import Brent.Paper2.Archive.Ambient.Flatten1.Row09
import Brent.Paper2.Archive.Ambient.Flatten1.Row10
import Brent.Paper2.Archive.Ambient.Flatten1.Row11
import Brent.Paper2.Archive.Ambient.Flatten1.Row12
import Brent.Paper2.Archive.Ambient.Flatten1.Row13
import Brent.Paper2.Archive.Ambient.Flatten1.Row14
import Brent.Paper2.Archive.Ambient.Flatten1.Row15
import Brent.Paper2.Archive.Ambient.Flatten1.Interface
import Brent.Paper2.Archive.Ambient.Flatten1.Structural

/-! All 4,096 original mode-1 Boolean checks, assembled from exact residual
certificates.  Nonpivot leaves are organized by j; the 2,048 pivot
checks follow structurally from exact embedding and support certificates.
The theorem's name, arguments and statement are unchanged. -/
namespace Brent.Paper2.Archive.AmbientChart
open Flatten1Certificate

theorem flatten1_checks (i j k : Fin 16) : flattenCheck 1 i j k=true := by
  rw [original_eq]
  fin_cases j
  · exact row00 i k
  · exact row01 i k
  · exact row02 i k
  · exact row03 i k
  · exact row04 i k
  · exact row05 i k
  · exact row06 i k
  · exact row07 i k
  · exact row08 i k
  · exact row09 i k
  · exact row10 i k
  · exact row11 i k
  · exact row12 i k
  · exact row13 i k
  · exact row14 i k
  · exact row15 i k

end Brent.Paper2.Archive.AmbientChart
