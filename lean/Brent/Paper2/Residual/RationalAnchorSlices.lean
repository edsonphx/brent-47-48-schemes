import Brent.Paper2.Residual.RationalAnchorTypes
import Brent.Paper2.Nonlinear.ReceivingAnchorCertificates

/-! The original rational receiving slices at the selected u=1 anchor.
The definition and its qualified name are unchanged. -/
namespace Brent.Paper2.Residual.RationalAnchor
open Brent.Paper2.Nonlinear.Receiving

def T (g : Fin 2) : Slices :=
  fun k => cache (anchorAggregate g k)

end Brent.Paper2.Residual.RationalAnchor
