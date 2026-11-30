import Brent.Paper2.Rank.DPS48.Steps
import Brent.Paper2.Rank.DPS48.Pivots
import Brent.Paper2.Rank.DPS48.Cover
import Brent.Paper2.Rank.DPS48.Order
import Brent.Paper2.TensorSlices.DPS

namespace Brent.Paper2
open Brent.PackedRank

private theorem dps_steps :
    ∀ i, checkStep 3 dpsOriginal dpsTrace i = true := dps48_step_checked

private theorem dps_pivots :
    ∀ i, checkPivot 3 dpsTrace i = true := dps48_pivots_checked

private theorem dps_cover :
    ∀ i, checkCover dpsTrace i = true := dps48_cover_checked

private theorem dps_order :
    ∀ i, checkOrder dpsTrace i = true := dps48_order_checked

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
