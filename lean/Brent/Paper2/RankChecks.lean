import Brent.Paper2.PackedTrace
import Brent.Paper2.TensorChecks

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

private theorem binary_steps (p : BinaryPoint) :
    ∀ i, checkStep 2 (binaryOriginal p) (binaryTrace p) i = true := by
  cases p <;> decide

private theorem binary_pivots (p : BinaryPoint) :
    ∀ i, checkPivot 2 (binaryTrace p) i = true := by
  cases p <;> decide

private theorem binary_cover (p : BinaryPoint) :
    ∀ i, checkCover (binaryTrace p) i = true := by
  cases p <;> decide

private theorem binary_order (p : BinaryPoint) :
    ∀ i, checkOrder (binaryTrace p) i = true := by
  cases p <;> decide

private theorem dps_steps :
    ∀ i, checkStep 3 dpsOriginal dpsTrace i = true := by decide

private theorem dps_pivots :
    ∀ i, checkPivot 3 dpsTrace i = true := by decide

private theorem dps_cover :
    ∀ i, checkCover dpsTrace i = true := by decide

private theorem dps_order :
    ∀ i, checkOrder dpsTrace i = true := by decide

theorem binary_jacobian_rank (p : BinaryPoint) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range
      (fun x : Variable Vertex Term47 => fun e : EquationIndex Vertex =>
        (binary p).jacobianColumn x e.1 e.2.1 e.2.2))) = 2117 := by
  exact rank_of_sparse_trace (binaryInt p)
    (rank_of_checks (p := 2) (by decide) equationNumber (binaryOriginal p)
      (binaryTrace p) (binary_steps p) (binary_pivots p) (binary_cover p)
      (order_of_checks _ (binary_order p)))

theorem binary_tangent_dimension (p : BinaryPoint) :
    Module.finrank (ZMod 2) (LinearMap.ker (differential (binary p))) = 139 := by
  exact nullity_of_rank (binary p) (binary_jacobian_rank p)

theorem dps48_scaled_jacobian_rank_mod3 :
    Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (Set.range
      (fun x : Variable Vertex Term48 => fun e : EquationIndex Vertex =>
        (dps48Int.map (Int.castRingHom (ZMod 3))).jacobianColumn x e.1 e.2.1 e.2.2))) =
      2153 := by
  exact rank_of_sparse_trace dps48Int
    (rank_of_checks (p := 3) (by decide) equationNumber dpsOriginal dpsTrace
      dps_steps dps_pivots dps_cover (order_of_checks _ dps_order))

theorem dps48_scaled_tangent_dimension_mod3 :
    Module.finrank (ZMod 3) (LinearMap.ker
      (differential (dps48Int.map (Int.castRingHom (ZMod 3))))) = 151 :=
  nullity_of_rank _ dps48_scaled_jacobian_rank_mod3

end Brent.Paper2
