import Brent.Paper2.Residual.ActualAnchorPhysicalData
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases

/-! Explicit left-inverse witnesses for the two original cyclic references.
These witnesses establish nonsingularity only. The original reference
matrices and original inverse program remain unchanged. -/
namespace Brent.Paper2.Residual.ActualCyclicReference
open ActualAnchor
local instance : Fact (Nat.Prime 3943) := ⟨by decide⟩

def leftInverse (g : Fin 2) : M :=
  if g=0 then
    !![3099,3893,3581,238,0,0,0,0;
      3323,3540,1962,3347,0,0,0,0;
      1856,2944,2472,3010,0,0,0,0;
      2960,2516,1980,2175,0,0,0,0;
      0,0,0,0,1827,1554,3171,935;
      0,0,0,0,1924,1736,24,2080;
      0,0,0,0,340,1947,2234,257;
      0,0,0,0,936,2147,2599,1949]
  else
    !![373,42,3859,301,0,0,0,0;
      1817,652,2808,2168,0,0,0,0;
      2304,1105,744,252,0,0,0,0;
      324,3671,3054,949,0,0,0,0;
      0,0,0,0,2919,3014,2755,3495;
      0,0,0,0,1228,870,3575,2305;
      0,0,0,0,2497,3886,141,599;
      0,0,0,0,3362,736,3547,3557]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem left_inverse (g : Fin 2) :
    leftInverse g * ActualAnchor.ref g = 1 := by
  apply Matrix.ext
  intro i
  fin_cases g <;> fin_cases i <;> decide +kernel

theorem det_ne_zero (g : Fin 2) : (ActualAnchor.ref g).det≠0 :=
  Matrix.det_ne_zero_of_left_inverse (left_inverse g)

end Brent.Paper2.Residual.ActualCyclicReference
