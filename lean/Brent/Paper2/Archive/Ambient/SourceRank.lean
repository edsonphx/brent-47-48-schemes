import Brent.Paper2.Archive.Ambient.Differential

namespace Brent.Paper2.Archive.AmbientChart.Differential
open Brent.PackedRank

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem source_integral : ∀ j : Fin 499, ∀ k : Fin 2304,
    (sourceEntry j k).den=1 := by decide +kernel

theorem source_steps : ∀ i : Fin 499, checkStep 3 sourceRow sourceTrace i=true := by decide +kernel
theorem source_pivots : ∀ i : Fin 499, checkPivot 3 sourceTrace i=true := by decide +kernel
theorem source_cover : ∀ i : Fin 499, checkCover sourceTrace i=true := by decide +kernel
theorem source_order : ∀ i : Fin 498, checkOrder sourceTrace i=true := by decide +kernel

theorem source_mod3 :
    Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (Set.range
      (fun i : Fin 499 => fun k : Fin 2304 => (red (sourceEntry i k) : ZMod 3))))=499 := by
  have h := rank_of_checks (p:=3) (by decide) (Equiv.refl (Fin 2304))
    sourceRow sourceTrace source_steps source_pivots source_cover
    (order_of_checks _ source_order)
  have he : (fun i : Fin 499 => Brent.SparseRow.decode (K:=ZMod 3)
      (fun k : Fin 2304 => k.val) (sourceRow i)) =
      fun i k => (red (sourceEntry i k) : ZMod 3) := by
    funext i k
    rw [Brent.SparseRow.decode,sourceRow,Brent.SparseRow.coefficient_ofIndexed]
    simp only [Fin.val_inj]
    simp
  rw [he] at h
  exact h

end Brent.Paper2.Archive.AmbientChart.Differential
