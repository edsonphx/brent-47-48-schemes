import Brent.Paper2.Archive.Ambient.ProjectedInverse.Data00
import Brent.Paper2.Archive.Ambient.ProjectedInverse.Data01
import Brent.Paper2.Archive.Ambient.ProjectedInverse.Data02
import Brent.Paper2.Archive.Ambient.ProjectedInverse.Data03
import Brent.Paper2.Archive.Ambient.ProjectedInverse.Data04
import Brent.Paper2.Archive.Ambient.ProjectedInverse.Data05
import Brent.Paper2.Archive.Ambient.ProjectedInverse.Data06
import Brent.Paper2.Archive.Ambient.ProjectedInverse.Data07

namespace Brent.Paper2.Archive.AmbientChart.Differential
open Brent.PackedRank

private def normalInverseRaw (j : Fin 1805) : Row :=
  match j.val / 64 with
  | 0 => NormalInverseData.rows0.getD (j.val % 64) zero
  | 1 => NormalInverseData.rows1.getD (j.val % 64) zero
  | 2 => NormalInverseData.rows2.getD (j.val % 64) zero
  | 3 => NormalInverseData.rows3.getD (j.val % 64) zero
  | 4 => NormalInverseData.rows4.getD (j.val % 64) zero
  | 5 => NormalInverseData.rows5.getD (j.val % 64) zero
  | 6 => NormalInverseData.rows6.getD (j.val % 64) zero
  | 7 => NormalInverseData.rows7.getD (j.val % 64) zero
  | 8 => NormalInverseData.rows8.getD (j.val % 64) zero
  | 9 => NormalInverseData.rows9.getD (j.val % 64) zero
  | 10 => NormalInverseData.rows10.getD (j.val % 64) zero
  | 11 => NormalInverseData.rows11.getD (j.val % 64) zero
  | 12 => NormalInverseData.rows12.getD (j.val % 64) zero
  | 13 => NormalInverseData.rows13.getD (j.val % 64) zero
  | 14 => NormalInverseData.rows14.getD (j.val % 64) zero
  | 15 => NormalInverseData.rows15.getD (j.val % 64) zero
  | 16 => NormalInverseData.rows16.getD (j.val % 64) zero
  | 17 => NormalInverseData.rows17.getD (j.val % 64) zero
  | 18 => NormalInverseData.rows18.getD (j.val % 64) zero
  | 19 => NormalInverseData.rows19.getD (j.val % 64) zero
  | 20 => NormalInverseData.rows20.getD (j.val % 64) zero
  | 21 => NormalInverseData.rows21.getD (j.val % 64) zero
  | 22 => NormalInverseData.rows22.getD (j.val % 64) zero
  | 23 => NormalInverseData.rows23.getD (j.val % 64) zero
  | 24 => NormalInverseData.rows24.getD (j.val % 64) zero
  | 25 => NormalInverseData.rows25.getD (j.val % 64) zero
  | 26 => NormalInverseData.rows26.getD (j.val % 64) zero
  | 27 => NormalInverseData.rows27.getD (j.val % 64) zero
  | 28 => NormalInverseData.rows28.getD (j.val % 64) zero
  | _ => zero

def normalInverseWitness : RightInverse.Witness 1805 1805 1805 := ⟨id,normalInverseRaw⟩

end Brent.Paper2.Archive.AmbientChart.Differential
