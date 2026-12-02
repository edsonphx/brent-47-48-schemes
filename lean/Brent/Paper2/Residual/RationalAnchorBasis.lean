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
local instance : Fact (Nat.Prime 3943) := ⟨by decide⟩


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reference_units : ∀ g : Fin 2, ∀ i j : I,
    (inv (ref g)*ref g) i j=(1 : M) i j := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem basis_units : ∀ g e : Fin 2, ∀ i j : Fin 4,
    (inv (basisPivot g e.val)*basisPivot g e.val) i j=
      (1 : Matrix (Fin 4) (Fin 4) Rat) i j := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem basis_binding : ∀ g : Fin 2, ∀ k i j : I,
    fromBasis g k i j=T g k i j := by decide +kernel



set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pair_units : ∀ e : Fin 2, ∀ i j : I,
    (inv (pairPivot e.val)*pairPivot e.val) i j=(1 : M) i j := by decide +kernel

end Brent.Paper2.Residual.RationalAnchor
