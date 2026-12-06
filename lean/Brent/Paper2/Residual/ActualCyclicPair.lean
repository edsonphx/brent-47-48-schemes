import Brent.Paper2.Residual.ActualAnchorCyclicData
import Brent.Paper2.Spectral.TransferJacobian
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases

/-! Nonsingularity of the two original paired cyclic-coordinate pivots.
The selected first eight packed rows, group order and four powers in
each group are the same as the rational paired-coordinate solve. -/
namespace Brent.Paper2.Residual.ActualCyclicPair
open ActualAnchor
open Brent.Paper2.Spectral.TransferJacobian (row col)
local instance : Fact (Nat.Prime 3943) := ⟨by norm_num⟩

def rowIndex (i : I) : Fin 32 := ⟨i.val,by omega⟩

def pivot (e : Fin 2) : M :=
  fun i j => ActualAnchor.powerBasis (Fin.ofNat 2 (j.val/4))
    (Fin.ofNat 8 (2*(Fin.ofNat 4 j.val).val+e.val))
    (row (rowIndex i)) (col e.val (rowIndex i))

def leftInverse (e : Fin 2) : M :=
  if e=0 then
    !![3414,2129,336,3647,2262,1248,142,1898;
      493,1818,587,3878,1443,782,1151,3648;
      2369,91,1219,393,1830,2670,2035,1496;
      1200,3227,2865,2987,3327,3671,2533,1185;
      3005,3932,2219,1193,2756,1551,3455,3239;
      469,1728,2307,2702,787,472,3405,1785;
      2571,3201,3097,603,2859,679,463,737;
      1876,3141,1733,1867,988,1888,165,2683]
  else
    !![2748,2737,2684,3152,2590,3084,1399,3440;
      1101,3704,722,2563,1775,906,3208,3627;
      656,1865,971,2908,1952,3720,2442,2697;
      1763,597,508,1201,592,140,3681,1630;
      3387,1247,3226,1726,977,2428,2791,287;
      991,119,3806,3770,0,2975,2991,615;
      959,1911,142,1657,768,1928,2718,488;
      1180,3576,2485,1802,1066,3614,3213,1799]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem left_inverse (e : Fin 2) : leftInverse e*pivot e=1 := by
  -- Each parity shares one kernel reduction of the original inverse and powers.
  fin_cases e <;> apply Matrix.ext <;> decide +kernel

theorem det_ne_zero (e : Fin 2) : (pivot e).det≠0 :=
  Matrix.det_ne_zero_of_left_inverse (left_inverse e)

end Brent.Paper2.Residual.ActualCyclicPair
