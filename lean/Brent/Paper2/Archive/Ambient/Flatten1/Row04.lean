import Brent.Paper2.Archive.Ambient.Flatten1.Row04I00
import Brent.Paper2.Archive.Ambient.Flatten1.Row04I01
import Brent.Paper2.Archive.Ambient.Flatten1.Row04I02
import Brent.Paper2.Archive.Ambient.Flatten1.Row04I03
import Brent.Paper2.Archive.Ambient.Flatten1.Row04I04
import Brent.Paper2.Archive.Ambient.Flatten1.Row04I05
import Brent.Paper2.Archive.Ambient.Flatten1.Row04I06
import Brent.Paper2.Archive.Ambient.Flatten1.Row04I07
import Brent.Paper2.Archive.Ambient.Flatten1.Row04I08
import Brent.Paper2.Archive.Ambient.Flatten1.Row04I09
import Brent.Paper2.Archive.Ambient.Flatten1.Row04I10
import Brent.Paper2.Archive.Ambient.Flatten1.Row04I11
import Brent.Paper2.Archive.Ambient.Flatten1.Row04I12
import Brent.Paper2.Archive.Ambient.Flatten1.Row04I13
import Brent.Paper2.Archive.Ambient.Flatten1.Row04I14
import Brent.Paper2.Archive.Ambient.Flatten1.Row04I15

/-! Mode-1 coordinate j=4: all 256 pairs (i,k), with no new closed computation. -/
namespace Brent.Paper2.Archive.AmbientChart.Flatten1Certificate

theorem row04 (i k : Fin 16) : cachedCheck i 4 k = true := by
  fin_cases i
  · exact row04_block00 k
  · exact row04_block01 k
  · exact row04_block02 k
  · exact row04_block03 k
  · exact row04_block04 k
  · exact row04_block05 k
  · exact row04_block06 k
  · exact row04_block07 k
  · exact row04_block08 k
  · exact row04_block09 k
  · exact row04_block10 k
  · exact row04_block11 k
  · exact row04_block12 k
  · exact row04_block13 k
  · exact row04_block14 k
  · exact row04_block15 k

end Brent.Paper2.Archive.AmbientChart.Flatten1Certificate
