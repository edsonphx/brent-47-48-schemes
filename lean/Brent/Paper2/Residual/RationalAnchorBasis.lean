import Brent.Paper2.Residual.RationalAnchorUnits
import Brent.Paper2.Residual.RationalAnchorSliceBinding
import Brent.Paper2.Residual.RationalAnchorCoefficientReduction
import Brent.Paper2.Residual.RationalAnchorData
import Brent.Paper2.Residual.GradedSpectralCoordinates
import Brent.Paper2.Nonlinear.EtaArchive
import Brent.Paper2.Residual.ActualAnchorPhysical
import Brent.Paper2.Residual.RationalReduction

/-! Exact rational physical coordinates, reconstructed from the
receiving map at the original u=1 anchor. The first four packed
rows are the basis pivots in all four grade/group choices. -/
namespace Brent.Paper2.Residual.RationalAnchor
open scoped BigOperators
open Brent.Paper2.Spectral.TransferJacobian
open Brent.Paper2.Nonlinear.Receiving
abbrev F := ActualAnchor.F
local instance : Fact (Nat.Prime 3943) := ⟨by norm_num⟩

end Brent.Paper2.Residual.RationalAnchor
