import Brent.Paper2.Archive.Ambient.Flatten1.Row02I00
import Brent.Paper2.Archive.Ambient.Flatten1.Row02I01
import Brent.Paper2.Archive.Ambient.Flatten1.Row02I02
import Brent.Paper2.Archive.Ambient.Flatten1.Row02I03
import Brent.Paper2.Archive.Ambient.Flatten1.Row02I04
import Brent.Paper2.Archive.Ambient.Flatten1.Row02I05
import Brent.Paper2.Archive.Ambient.Flatten1.Row02I06
import Brent.Paper2.Archive.Ambient.Flatten1.Row02I07
import Brent.Paper2.Archive.Ambient.Flatten1.Row02I08
import Brent.Paper2.Archive.Ambient.Flatten1.Row02I09
import Brent.Paper2.Archive.Ambient.Flatten1.Row02I10
import Brent.Paper2.Archive.Ambient.Flatten1.Row02I11
import Brent.Paper2.Archive.Ambient.Flatten1.Row02I12
import Brent.Paper2.Archive.Ambient.Flatten1.Row02I13
import Brent.Paper2.Archive.Ambient.Flatten1.Row02I14
import Brent.Paper2.Archive.Ambient.Flatten1.Row02I15

/-! Mode-1 coordinate j=2: all 256 pairs (i,k), with no new closed computation. -/
namespace Brent.Paper2.Archive.AmbientChart.Flatten1Certificate

theorem row02 (i k : Fin 16) : cachedCheck i 2 k = true := by
  fin_cases i
  · exact row02_block00 k
  · exact row02_block01 k
  · exact row02_block02 k
  · exact row02_block03 k
  · exact row02_block04 k
  · exact row02_block05 k
  · exact row02_block06 k
  · exact row02_block07 k
  · exact row02_block08 k
  · exact row02_block09 k
  · exact row02_block10 k
  · exact row02_block11 k
  · exact row02_block12 k
  · exact row02_block13 k
  · exact row02_block14 k
  · exact row02_block15 k

end Brent.Paper2.Archive.AmbientChart.Flatten1Certificate
