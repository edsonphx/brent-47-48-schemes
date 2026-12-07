import Brent.Paper2.RestrictedTangents.External.Ambient.Quarter.Witness

namespace Brent.Paper2.RestrictedTangents.External.Ambient.Quarter
open Brent.PackedRank

def checkAt (i : Fin 2153) : Bool :=
  checkStep 3 (witness.original source) witness.trace i &&
    (checkPivot 3 witness.trace i &&
      decide (witness.lookup (witness.var i).val = some i))

end Brent.Paper2.RestrictedTangents.External.Ambient.Quarter
