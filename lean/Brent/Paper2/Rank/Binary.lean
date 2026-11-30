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
import Brent.Paper2.TensorSlices.Binary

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


end Brent.Paper2
