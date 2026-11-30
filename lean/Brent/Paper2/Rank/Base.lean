import Brent.Paper2.PackedTrace

/-! Actual rank goals. The reductions are deliberately ordinary decide,
not native_decide. The first compilation pass may need smaller chunks or
explicit packed witnesses instead of recomputing the trace generator.
No claim of a successful Lean run is made in this writing branch. -/
namespace Brent.Paper2
open Brent.PackedRank

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def binaryOriginal (p : BinaryPoint) (i : Fin 2256) : SparseRow.Row :=
  sparseJacobianColumn (binaryInt p) ((variableNumber 47).symm i)

def dpsOriginal (i : Fin 2304) : SparseRow.Row :=
  sparseJacobianColumn dps48Int ((variableNumber 48).symm i)

def binaryTrace (p : BinaryPoint) : Trace 2256 4096 2117 :=
  build 2 (binaryOriginal p)

def dpsTrace : Trace 2304 4096 2153 := build 3 dpsOriginal


end Brent.Paper2
