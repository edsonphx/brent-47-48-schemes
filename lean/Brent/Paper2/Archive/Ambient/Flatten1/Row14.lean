import Brent.Paper2.Archive.Ambient.Flatten1.Row14I00
import Brent.Paper2.Archive.Ambient.Flatten1.Row14I01
import Brent.Paper2.Archive.Ambient.Flatten1.Row14I02
import Brent.Paper2.Archive.Ambient.Flatten1.Row14I03
import Brent.Paper2.Archive.Ambient.Flatten1.Row14I04
import Brent.Paper2.Archive.Ambient.Flatten1.Row14I05
import Brent.Paper2.Archive.Ambient.Flatten1.Row14I06
import Brent.Paper2.Archive.Ambient.Flatten1.Row14I07
import Brent.Paper2.Archive.Ambient.Flatten1.Row14I08
import Brent.Paper2.Archive.Ambient.Flatten1.Row14I09
import Brent.Paper2.Archive.Ambient.Flatten1.Row14I10
import Brent.Paper2.Archive.Ambient.Flatten1.Row14I11
import Brent.Paper2.Archive.Ambient.Flatten1.Row14I12
import Brent.Paper2.Archive.Ambient.Flatten1.Row14I13
import Brent.Paper2.Archive.Ambient.Flatten1.Row14I14
import Brent.Paper2.Archive.Ambient.Flatten1.Row14I15

/-! Mode-1 coordinate j=14: all 256 pairs (i,k), with no new closed computation. -/
namespace Brent.Paper2.Archive.AmbientChart.Flatten1Certificate

theorem row14 (i k : Fin 16) : cachedCheck i 14 k = true := by
  fin_cases i
  · exact row14_block00 k
  · exact row14_block01 k
  · exact row14_block02 k
  · exact row14_block03 k
  · exact row14_block04 k
  · exact row14_block05 k
  · exact row14_block06 k
  · exact row14_block07 k
  · exact row14_block08 k
  · exact row14_block09 k
  · exact row14_block10 k
  · exact row14_block11 k
  · exact row14_block12 k
  · exact row14_block13 k
  · exact row14_block14 k
  · exact row14_block15 k

end Brent.Paper2.Archive.AmbientChart.Flatten1Certificate
