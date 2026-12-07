import Brent.Paper2.Archive.Ambient.Flatten1.Row10I00
import Brent.Paper2.Archive.Ambient.Flatten1.Row10I01
import Brent.Paper2.Archive.Ambient.Flatten1.Row10I02
import Brent.Paper2.Archive.Ambient.Flatten1.Row10I03
import Brent.Paper2.Archive.Ambient.Flatten1.Row10I04
import Brent.Paper2.Archive.Ambient.Flatten1.Row10I05
import Brent.Paper2.Archive.Ambient.Flatten1.Row10I06
import Brent.Paper2.Archive.Ambient.Flatten1.Row10I07
import Brent.Paper2.Archive.Ambient.Flatten1.Row10I08
import Brent.Paper2.Archive.Ambient.Flatten1.Row10I09
import Brent.Paper2.Archive.Ambient.Flatten1.Row10I10
import Brent.Paper2.Archive.Ambient.Flatten1.Row10I11
import Brent.Paper2.Archive.Ambient.Flatten1.Row10I12
import Brent.Paper2.Archive.Ambient.Flatten1.Row10I13
import Brent.Paper2.Archive.Ambient.Flatten1.Row10I14
import Brent.Paper2.Archive.Ambient.Flatten1.Row10I15

/-! Mode-1 coordinate j=10: all 256 pairs (i,k), with no new closed computation. -/
namespace Brent.Paper2.Archive.AmbientChart.Flatten1Certificate

theorem row10 (i k : Fin 16) : cachedCheck i 10 k = true := by
  fin_cases i
  · exact row10_block00 k
  · exact row10_block01 k
  · exact row10_block02 k
  · exact row10_block03 k
  · exact row10_block04 k
  · exact row10_block05 k
  · exact row10_block06 k
  · exact row10_block07 k
  · exact row10_block08 k
  · exact row10_block09 k
  · exact row10_block10 k
  · exact row10_block11 k
  · exact row10_block12 k
  · exact row10_block13 k
  · exact row10_block14 k
  · exact row10_block15 k

end Brent.Paper2.Archive.AmbientChart.Flatten1Certificate
