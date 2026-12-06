import Brent.Paper2.Orbit.DPS48Original
import Brent.Paper2.PackedTrace
import Brent.Paper2.Orbit.Families
import Brent.Paper2.RationalUpper

/-! Explicit selection of 141 independent symmetry generators at
the original DPS48 point. The three omitted generators are 47,
142 and 143, in the vertex/scaling numbering of Orbit.Base. -/
namespace Brent.Paper2.Orbit.DPS48
open Brent.PackedRank

def trace : Trace 141 2304 141 := build 3 original

end Brent.Paper2.Orbit.DPS48
