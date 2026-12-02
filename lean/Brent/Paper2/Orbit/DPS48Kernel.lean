import Brent.Paper2.Orbit.DPS48Directions
import Brent.Paper2.Orbit.CoefficientKernel
import Brent.Paper2.TensorSlices.DPS48Tensor

/-! The selected 141 integral symmetry directions annihilate the exact
integral DPS48 Jacobian. The proof uses the original integral tensor identity with
scale sixteen and performs no new finite Jacobian replay. -/
namespace Brent.Paper2.Orbit.DPS48
open scoped BigOperators

/-- Exact integral kernel equations for every selected orbit direction. -/
theorem integral_kernel (i : Fin 141) (a b c : MatEntry) :
    (∑ s : Fin 48,
      (dps48Int.v s b * dps48Int.w s c * rowInt i (s, .u, a) +
        dps48Int.u s a * dps48Int.w s c * rowInt i (s, .v, b) +
        dps48Int.u s a * dps48Int.v s b * rowInt i (s, .w, c))) = 0 :=
  coefficient_differential dps48Int 16 dps48Int_scaled_solves (directions i) a b c

end Brent.Paper2.Orbit.DPS48
