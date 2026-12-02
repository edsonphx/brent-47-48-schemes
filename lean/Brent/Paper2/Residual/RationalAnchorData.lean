import Brent.Paper2.Residual.GradedSpectralCoordinates
import Brent.Paper2.Nonlinear.ReceivingAnchorCertificates

/-! The original rational receiving slices at the marked anchor.
These data definitions are independent of the physical minor
certificates and retain their established qualified names. -/
namespace Brent.Paper2.Residual.RationalAnchor
open Brent.Paper2.Nonlinear.Receiving
abbrev M := Matrix I I Rat
abbrev Slices := I → M

def T (g : Fin 2) : Slices :=
  fun k => cache (anchorAggregate g k)

end Brent.Paper2.Residual.RationalAnchor
