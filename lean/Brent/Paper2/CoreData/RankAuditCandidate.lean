import Brent.Paper2.CoreData.RankAudit

namespace Brent.Paper2.ActualCore.RankAudit
open Brent.PackedRank

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem candidate_steps : ∀ i : Fin 384,
    checkStep 3 (original candidate) candidateTrace i = true := by decide +kernel

theorem candidate_pivots : ∀ i : Fin 348,
    checkPivot 3 candidateTrace i = true := by decide +kernel

theorem candidate_cover : ∀ i : Fin 384,
    checkCover candidateTrace i = true := by decide +kernel

theorem candidate_order : ∀ i : Fin 347,
    checkOrder candidateTrace i = true := by decide +kernel

theorem candidate_rank_mod3 :
    Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (Set.range
      (fun c : Fin 384 => fun e : Fin 512 =>
        (jacEntry candidate c e : ZMod 3)))) = 348 := by
  have h := rank_of_checks (p:=3) (by decide) (Equiv.refl (Fin 512))
    (original candidate) candidateTrace candidate_steps candidate_pivots
    candidate_cover (order_of_checks _ candidate_order)
  have he : (fun c : Fin 384 => SparseRow.decode (K:=ZMod 3)
      (fun e : Fin 512 => ((Equiv.refl (Fin 512)) e).val)
        (original candidate c)) =
      fun c e => (jacEntry candidate c e : ZMod 3) := by
    funext c e
    simp [SparseRow.decode,original_entry]
  rw [he] at h
  exact h

/-- The repaired actual mark has the certified fixed-target modular rank. -/
theorem corrected_rank_mod3 :
    Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (Set.range
      (fun c : Fin 384 => fun e : Fin 512 =>
        (jacEntry (fun s m i => (ActualCore.markFactor (s,m,i)).num) c e : ZMod 3)))) = 348 :=
  candidate_rank_mod3

end Brent.Paper2.ActualCore.RankAudit
