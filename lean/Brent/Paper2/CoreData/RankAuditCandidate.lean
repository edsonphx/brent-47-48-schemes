import Brent.Paper2.CoreData.RankAuditInverse.Candidate.Checked

namespace Brent.Paper2.ActualCore.RankAudit
open Brent.PackedRank

/-! Exact modular rank from the original-bound inverse (lower bound) and
row-span factorization (upper bound), without replaying elimination. -/
theorem candidate_rank_mod3 :
    Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (Set.range
      (fun c : Fin 384 => fun e : Fin 512 =>
        (jacEntry candidate c e : ZMod 3)))) = 348 := by
  have hlo := RightInverse.rank_lower (p:=3) (by decide) (Equiv.refl (Fin 512))
    candidateCertRows candidateCertWitness candidateCertLowerChecked
  have hhi := RowSpan.rank_upper (w:=512) candidateCertRows candidateCertPacked
    candidateCertWitness.select candidateCertCoeff candidateCertPacked_eq candidateCertUpperChecked
  have he : (fun c : Fin 384 => SparseRow.decode (K:=ZMod 3)
      (fun e : Fin 512 => e.val) (candidateCertRows c)) =
      fun c e => (jacEntry candidate c e : ZMod 3) := by
    funext c e
    rw [← candidateCertOriginal c, SparseRow.decode, original_entry]
  change 348 ≤ Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (Set.range
    (fun c : Fin 384 => SparseRow.decode (K:=ZMod 3) (fun e : Fin 512 => e.val) (candidateCertRows c)))) at hlo
  rw [he] at hlo hhi
  exact le_antisymm hhi hlo

/-- The repaired actual mark has the certified fixed-target modular rank. -/
theorem corrected_rank_mod3 :
    Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (Set.range
      (fun c : Fin 384 => fun e : Fin 512 =>
        (jacEntry (fun s m i => (ActualCore.markFactor (s,m,i)).num) c e : ZMod 3)))) = 348 :=
  candidate_rank_mod3

end Brent.Paper2.ActualCore.RankAudit
