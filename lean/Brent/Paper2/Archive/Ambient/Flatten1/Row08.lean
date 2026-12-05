import Brent.Paper2.Archive.Ambient.Flatten1.Row08I00
import Brent.Paper2.Archive.Ambient.Flatten1.Row08I01
import Brent.Paper2.Archive.Ambient.Flatten1.Row08I02
import Brent.Paper2.Archive.Ambient.Flatten1.Row08I03
import Brent.Paper2.Archive.Ambient.Flatten1.Row08I04
import Brent.Paper2.Archive.Ambient.Flatten1.Row08I05
import Brent.Paper2.Archive.Ambient.Flatten1.Row08I06
import Brent.Paper2.Archive.Ambient.Flatten1.Row08I07
import Brent.Paper2.Archive.Ambient.Flatten1.Row08I08
import Brent.Paper2.Archive.Ambient.Flatten1.Row08I09
import Brent.Paper2.Archive.Ambient.Flatten1.Row08I10
import Brent.Paper2.Archive.Ambient.Flatten1.Row08I11
import Brent.Paper2.Archive.Ambient.Flatten1.Row08I12
import Brent.Paper2.Archive.Ambient.Flatten1.Row08I13
import Brent.Paper2.Archive.Ambient.Flatten1.Row08I14
import Brent.Paper2.Archive.Ambient.Flatten1.Row08I15

/-! Mode-1 coordinate j=8: all 256 pairs (i,k), with no new closed computation. -/
namespace Brent.Paper2.Archive.AmbientChart.Flatten1Certificate

theorem row08 (i k : Fin 16) : cachedCheck i 8 k = true := by
  fin_cases i
  · exact row08_block00 k
  · exact row08_block01 k
  · exact row08_block02 k
  · exact row08_block03 k
  · exact row08_block04 k
  · exact row08_block05 k
  · exact row08_block06 k
  · exact row08_block07 k
  · exact row08_block08 k
  · exact row08_block09 k
  · exact row08_block10 k
  · exact row08_block11 k
  · exact row08_block12 k
  · exact row08_block13 k
  · exact row08_block14 k
  · exact row08_block15 k

end Brent.Paper2.Archive.AmbientChart.Flatten1Certificate
