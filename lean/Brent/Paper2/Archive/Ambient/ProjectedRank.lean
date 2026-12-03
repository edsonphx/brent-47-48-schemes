import Brent.Paper2.Archive.Ambient.ProjectedJacobian

namespace Brent.Paper2.Archive.AmbientChart.Differential
open Brent.PackedRank

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem normal_steps : ∀ i : Fin 2304, checkStep 3 normalRow normalTrace i=true := by decide +kernel
theorem normal_pivots : ∀ i : Fin 1805, checkPivot 3 normalTrace i=true := by decide +kernel
theorem normal_cover : ∀ i : Fin 2304, checkCover normalTrace i=true := by decide +kernel
theorem normal_order : ∀ i : Fin 1804, checkOrder normalTrace i=true := by decide +kernel

theorem normal_mod3 :
    Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (Set.range
      (fun i : Fin 2304 => Brent.SparseRow.decode (K:=ZMod 3)
        (fun k : Fin 4096 => k.val) (normalRow i))))=1805 := by
  exact rank_of_checks (p:=3) (by decide) (Equiv.refl (Fin 4096))
    normalRow normalTrace normal_steps normal_pivots normal_cover
    (order_of_checks _ normal_order)

end Brent.Paper2.Archive.AmbientChart.Differential
