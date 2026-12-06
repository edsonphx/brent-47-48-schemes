import Brent.Paper2.CoreData.RankAuditInverse.Candidate.Input

namespace Brent.Paper2.ActualCore.RankAudit
open Brent.PackedRank

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem candidateCertBind0 : ∀ j : Fin 8,
    (candidateCertBinding) (Fin.ofNat 384 (0+j.val)) = true := by
  decide +kernel

theorem candidateCertBind1 : ∀ j : Fin 8,
    (candidateCertBinding) (Fin.ofNat 384 (8+j.val)) = true := by
  decide +kernel

theorem candidateCertBind2 : ∀ j : Fin 8,
    (candidateCertBinding) (Fin.ofNat 384 (16+j.val)) = true := by
  decide +kernel

theorem candidateCertBind3 : ∀ j : Fin 8,
    (candidateCertBinding) (Fin.ofNat 384 (24+j.val)) = true := by
  decide +kernel

theorem candidateCertBind4 : ∀ j : Fin 8,
    (candidateCertBinding) (Fin.ofNat 384 (32+j.val)) = true := by
  decide +kernel

theorem candidateCertBind5 : ∀ j : Fin 8,
    (candidateCertBinding) (Fin.ofNat 384 (40+j.val)) = true := by
  decide +kernel

theorem candidateCertBind6 : ∀ j : Fin 8,
    (candidateCertBinding) (Fin.ofNat 384 (48+j.val)) = true := by
  decide +kernel

theorem candidateCertBind7 : ∀ j : Fin 8,
    (candidateCertBinding) (Fin.ofNat 384 (56+j.val)) = true := by
  decide +kernel

end Brent.Paper2.ActualCore.RankAudit
