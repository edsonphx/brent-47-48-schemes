import Brent.Paper2.JetCertificate.OriginalPivot.Indices
import Brent.Paper2.JetCertificate.OriginalPivot.Data.Block00
import Brent.Paper2.JetCertificate.OriginalPivot.Data.Block01
import Brent.Paper2.JetCertificate.OriginalPivot.Data.Block02
import Brent.Paper2.JetCertificate.OriginalPivot.Data.Block03
import Brent.Paper2.JetCertificate.OriginalPivot.Data.Block04
import Brent.Paper2.JetCertificate.OriginalPivot.Data.Block05
import Brent.Paper2.JetCertificate.OriginalPivot.Data.Block06
import Brent.Paper2.JetCertificate.OriginalPivot.Data.Block07
import Brent.Paper2.JetCertificate.OriginalPivot.Data.Block08
import Brent.Paper2.JetCertificate.OriginalPivot.Data.Block09
import Brent.Paper2.JetCertificate.OriginalPivot.Data.Block10
import Brent.Paper2.JetCertificate.OriginalPivot.Data.Block11
import Brent.Paper2.JetCertificate.OriginalPivot.Data.Block12
import Brent.Paper2.JetCertificate.OriginalPivot.Data.Block13
import Brent.Paper2.JetCertificate.OriginalPivot.Data.Block14
import Brent.Paper2.JetCertificate.OriginalPivot.Data.Block15
import Brent.Paper2.JetCertificate.OriginalPivot.Data.Block16

namespace Brent.Paper2.JetCertificate.OriginalPivot
open Brent
open Brent.PackedRank Brent.PackedRank.RightInverse
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def raw (j : PIdx) : Row :=
  match j.val / 128 with
  | 0 => inverseBlock0.getD (j.val%128) zero
  | 1 => inverseBlock1.getD (j.val%128) zero
  | 2 => inverseBlock2.getD (j.val%128) zero
  | 3 => inverseBlock3.getD (j.val%128) zero
  | 4 => inverseBlock4.getD (j.val%128) zero
  | 5 => inverseBlock5.getD (j.val%128) zero
  | 6 => inverseBlock6.getD (j.val%128) zero
  | 7 => inverseBlock7.getD (j.val%128) zero
  | 8 => inverseBlock8.getD (j.val%128) zero
  | 9 => inverseBlock9.getD (j.val%128) zero
  | 10 => inverseBlock10.getD (j.val%128) zero
  | 11 => inverseBlock11.getD (j.val%128) zero
  | 12 => inverseBlock12.getD (j.val%128) zero
  | 13 => inverseBlock13.getD (j.val%128) zero
  | 14 => inverseBlock14.getD (j.val%128) zero
  | 15 => inverseBlock15.getD (j.val%128) zero
  | 16 => inverseBlock16.getD (j.val%128) zero
  | _ => zero

def witness : Witness 2153 2153 2153 := ⟨id, raw⟩

end Brent.Paper2.JetCertificate.OriginalPivot
