import Brent.Paper2.Rank.AT47.Steps
import Brent.Paper2.Rank.AT47.Pivots
import Brent.Paper2.Rank.AT47.Cover
import Brent.Paper2.Rank.AT47.Order
import Brent.Paper2.Rank.KM47.Steps
import Brent.Paper2.Rank.KM47.Pivots
import Brent.Paper2.Rank.KM47.Cover
import Brent.Paper2.Rank.KM47.Order
import Brent.Paper2.Rank.C3.Steps
import Brent.Paper2.Rank.C3.Pivots
import Brent.Paper2.Rank.C3.Cover
import Brent.Paper2.Rank.C3.Order
import Brent.Paper2.Rank.C4.Steps
import Brent.Paper2.Rank.C4.Pivots
import Brent.Paper2.Rank.C4.Cover
import Brent.Paper2.Rank.C4.Order
import Brent.Paper2.Rank.C5.Steps
import Brent.Paper2.Rank.C5.Pivots
import Brent.Paper2.Rank.C5.Cover
import Brent.Paper2.Rank.C5.Order
import Brent.Paper2.Rank.Gamma47B.Steps
import Brent.Paper2.Rank.Gamma47B.Pivots
import Brent.Paper2.Rank.Gamma47B.Cover
import Brent.Paper2.Rank.Gamma47B.Order
import Brent.Paper2.Rank.DPS48.Steps
import Brent.Paper2.Rank.DPS48.Pivots
import Brent.Paper2.Rank.DPS48.Cover
import Brent.Paper2.Rank.DPS48.Order
import Brent.Paper2.TensorChecks

namespace Brent.Paper2
open Brent.PackedRank

private theorem binary_steps (p : BinaryPoint) :
    ∀ i, checkStep 2 (binaryOriginal p) (binaryTrace p) i = true := by
  cases p <;> first
  | exact at47_step_checked
  | exact km47_step_checked
  | exact c3_step_checked
  | exact c4_step_checked
  | exact c5_step_checked
  | exact gamma47B_step_checked

private theorem binary_pivots (p : BinaryPoint) :
    ∀ i, checkPivot 2 (binaryTrace p) i = true := by
  cases p <;> first
  | exact at47_pivots_checked
  | exact km47_pivots_checked
  | exact c3_pivots_checked
  | exact c4_pivots_checked
  | exact c5_pivots_checked
  | exact gamma47B_pivots_checked

private theorem binary_cover (p : BinaryPoint) :
    ∀ i, checkCover (binaryTrace p) i = true := by
  cases p <;> first
  | exact at47_cover_checked
  | exact km47_cover_checked
  | exact c3_cover_checked
  | exact c4_cover_checked
  | exact c5_cover_checked
  | exact gamma47B_cover_checked

private theorem binary_order (p : BinaryPoint) :
    ∀ i, checkOrder (binaryTrace p) i = true := by
  cases p <;> first
  | exact at47_order_checked
  | exact km47_order_checked
  | exact c3_order_checked
  | exact c4_order_checked
  | exact c5_order_checked
  | exact gamma47B_order_checked

private theorem dps_steps :
    ∀ i, checkStep 3 dpsOriginal dpsTrace i = true := dps48_step_checked

private theorem dps_pivots :
    ∀ i, checkPivot 3 dpsTrace i = true := dps48_pivots_checked

private theorem dps_cover :
    ∀ i, checkCover dpsTrace i = true := dps48_cover_checked

private theorem dps_order :
    ∀ i, checkOrder dpsTrace i = true := dps48_order_checked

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
