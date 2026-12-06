import Brent.Paper2.Residual.RationalCyclicPairTransport
import Brent.Paper2.Residual.RationalCyclicCoefficientTransport

/-! The original rational cyclic-coordinate inverses, recovered from their
exact modular pivots through denominator-safe matrix transport. -/
namespace Brent.Paper2.Residual.RationalAnchor
open scoped BigOperators
open Brent.Paper2.Nonlinear.Receiving
local instance : Fact (Nat.Prime 3943) := ⟨by norm_num⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reference_units : ∀ g : Fin 2, ∀ i j : I,
    (inv (ref g)*ref g) i j=(1 : M) i j := by
  intro g i j
  exact congrFun (congrFun (inv_left (ref g)
    (RationalAnchorReduction.reference_det_ne_zero g)) i) j

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem basis_units : ∀ g e : Fin 2, ∀ i j : Fin 4,
    (inv (basisPivot g e.val)*basisPivot g e.val) i j=
      (1 : Matrix (Fin 4) (Fin 4) Rat) i j := by
  intro g e i j
  exact congrFun (congrFun (inv_left (basisPivot g e.val)
    (RationalAnchorReduction.coefficient_pivot_det_ne_zero g e)) i) j

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pair_units : ∀ e : Fin 2, ∀ i j : I,
    (inv (pairPivot e.val)*pairPivot e.val) i j=(1 : M) i j := by
  intro e i j
  exact congrFun (congrFun (inv_left (pairPivot e.val)
    (RationalAnchorReduction.pair_pivot_det_ne_zero e)) i) j

end Brent.Paper2.Residual.RationalAnchor
