import Brent.Paper2.CoreData.RankAuditInverse.Candidate.Input

namespace Brent.Paper2.ActualCore.RankAudit
open Brent.PackedRank

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem candidateCertBind24 : ∀ j : Fin 8,
    (candidateCertBinding) (Fin.ofNat 384 (192+j.val)) = true := by
  decide +kernel

theorem candidateCertBind25 : ∀ j : Fin 8,
    (candidateCertBinding) (Fin.ofNat 384 (200+j.val)) = true := by
  decide +kernel

theorem candidateCertBind26 : ∀ j : Fin 8,
    (candidateCertBinding) (Fin.ofNat 384 (208+j.val)) = true := by
  decide +kernel

theorem candidateCertBind27 : ∀ j : Fin 8,
    (candidateCertBinding) (Fin.ofNat 384 (216+j.val)) = true := by
  decide +kernel

theorem candidateCertBind28 : ∀ j : Fin 8,
    (candidateCertBinding) (Fin.ofNat 384 (224+j.val)) = true := by
  decide +kernel

theorem candidateCertBind29 : ∀ j : Fin 8,
    (candidateCertBinding) (Fin.ofNat 384 (232+j.val)) = true := by
  decide +kernel

theorem candidateCertBind30 : ∀ j : Fin 8,
    (candidateCertBinding) (Fin.ofNat 384 (240+j.val)) = true := by
  decide +kernel

theorem candidateCertBind31 : ∀ j : Fin 8,
    (candidateCertBinding) (Fin.ofNat 384 (248+j.val)) = true := by
  decide +kernel

end Brent.Paper2.ActualCore.RankAudit
