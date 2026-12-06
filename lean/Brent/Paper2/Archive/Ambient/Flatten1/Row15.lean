import Brent.Paper2.Archive.Ambient.Flatten1.Row15I00
import Brent.Paper2.Archive.Ambient.Flatten1.Row15I01
import Brent.Paper2.Archive.Ambient.Flatten1.Row15I02
import Brent.Paper2.Archive.Ambient.Flatten1.Row15I03
import Brent.Paper2.Archive.Ambient.Flatten1.Row15I04
import Brent.Paper2.Archive.Ambient.Flatten1.Row15I05
import Brent.Paper2.Archive.Ambient.Flatten1.Row15I06
import Brent.Paper2.Archive.Ambient.Flatten1.Row15I07
import Brent.Paper2.Archive.Ambient.Flatten1.Row15I08
import Brent.Paper2.Archive.Ambient.Flatten1.Row15I09
import Brent.Paper2.Archive.Ambient.Flatten1.Row15I10
import Brent.Paper2.Archive.Ambient.Flatten1.Row15I11
import Brent.Paper2.Archive.Ambient.Flatten1.Row15I12
import Brent.Paper2.Archive.Ambient.Flatten1.Row15I13
import Brent.Paper2.Archive.Ambient.Flatten1.Row15I14
import Brent.Paper2.Archive.Ambient.Flatten1.Row15I15

/-! Mode-1 coordinate j=15: all 256 pairs (i,k), with no new closed computation. -/
namespace Brent.Paper2.Archive.AmbientChart.Flatten1Certificate

theorem row15 (i k : Fin 16) : cachedCheck i 15 k = true := by
  fin_cases i
  · exact row15_block00 k
  · exact row15_block01 k
  · exact row15_block02 k
  · exact row15_block03 k
  · exact row15_block04 k
  · exact row15_block05 k
  · exact row15_block06 k
  · exact row15_block07 k
  · exact row15_block08 k
  · exact row15_block09 k
  · exact row15_block10 k
  · exact row15_block11 k
  · exact row15_block12 k
  · exact row15_block13 k
  · exact row15_block14 k
  · exact row15_block15 k

end Brent.Paper2.Archive.AmbientChart.Flatten1Certificate
