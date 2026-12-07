import Brent.Paper2.Archive.Ambient.Flatten1.Row06I00
import Brent.Paper2.Archive.Ambient.Flatten1.Row06I01
import Brent.Paper2.Archive.Ambient.Flatten1.Row06I02
import Brent.Paper2.Archive.Ambient.Flatten1.Row06I03
import Brent.Paper2.Archive.Ambient.Flatten1.Row06I04
import Brent.Paper2.Archive.Ambient.Flatten1.Row06I05
import Brent.Paper2.Archive.Ambient.Flatten1.Row06I06
import Brent.Paper2.Archive.Ambient.Flatten1.Row06I07
import Brent.Paper2.Archive.Ambient.Flatten1.Row06I08
import Brent.Paper2.Archive.Ambient.Flatten1.Row06I09
import Brent.Paper2.Archive.Ambient.Flatten1.Row06I10
import Brent.Paper2.Archive.Ambient.Flatten1.Row06I11
import Brent.Paper2.Archive.Ambient.Flatten1.Row06I12
import Brent.Paper2.Archive.Ambient.Flatten1.Row06I13
import Brent.Paper2.Archive.Ambient.Flatten1.Row06I14
import Brent.Paper2.Archive.Ambient.Flatten1.Row06I15

/-! Mode-1 coordinate j=6: all 256 pairs (i,k), with no new closed computation. -/
namespace Brent.Paper2.Archive.AmbientChart.Flatten1Certificate

theorem row06 (i k : Fin 16) : cachedCheck i 6 k = true := by
  fin_cases i
  · exact row06_block00 k
  · exact row06_block01 k
  · exact row06_block02 k
  · exact row06_block03 k
  · exact row06_block04 k
  · exact row06_block05 k
  · exact row06_block06 k
  · exact row06_block07 k
  · exact row06_block08 k
  · exact row06_block09 k
  · exact row06_block10 k
  · exact row06_block11 k
  · exact row06_block12 k
  · exact row06_block13 k
  · exact row06_block14 k
  · exact row06_block15 k

end Brent.Paper2.Archive.AmbientChart.Flatten1Certificate
