import Brent.Paper2.CoreData.RankAuditInverse.Raw.Checked

namespace Brent.Paper2.ActualCore.RankAudit
open Brent.PackedRank

/-! Exact modular rank from the original-bound inverse (lower bound) and
row-span factorization (upper bound), without replaying elimination. -/
theorem raw_rank_mod3 :
    Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (Set.range
      (fun c : Fin 384 => fun e : Fin 512 =>
        (jacEntry raw c e : ZMod 3)))) = 350 := by
  have hlo := RightInverse.rank_lower (p:=3) (by decide) (Equiv.refl (Fin 512))
    rawCertRows rawCertWitness rawCertLowerChecked
  have hhi := RowSpan.rank_upper (w:=512) rawCertRows rawCertPacked
    rawCertWitness.select rawCertCoeff rawCertPacked_eq rawCertUpperChecked
  have he : (fun c : Fin 384 => SparseRow.decode (K:=ZMod 3)
      (fun e : Fin 512 => e.val) (rawCertRows c)) =
      fun c e => (jacEntry raw c e : ZMod 3) := by
    funext c e
    rw [← rawCertOriginal c, SparseRow.decode, original_entry]
  change 350 ≤ Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (Set.range
    (fun c : Fin 384 => SparseRow.decode (K:=ZMod 3) (fun e : Fin 512 => e.val) (rawCertRows c)))) at hlo
  rw [he] at hlo hhi
  exact le_antisymm hhi hlo


end Brent.Paper2.ActualCore.RankAudit
