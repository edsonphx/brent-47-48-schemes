import Brent.Paper2.CoreData.RankAuditInverse.Candidate.Input

namespace Brent.Paper2.ActualCore.RankAudit
open Brent.PackedRank

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem candidateCertBind16 : ∀ j : Fin 8,
    (candidateCertBinding) (Fin.ofNat 384 (128+j.val)) = true := by
  decide +kernel

theorem candidateCertBind17 : ∀ j : Fin 8,
    (candidateCertBinding) (Fin.ofNat 384 (136+j.val)) = true := by
  decide +kernel

theorem candidateCertBind18 : ∀ j : Fin 8,
    (candidateCertBinding) (Fin.ofNat 384 (144+j.val)) = true := by
  decide +kernel

theorem candidateCertBind19 : ∀ j : Fin 8,
    (candidateCertBinding) (Fin.ofNat 384 (152+j.val)) = true := by
  decide +kernel

theorem candidateCertBind20 : ∀ j : Fin 8,
    (candidateCertBinding) (Fin.ofNat 384 (160+j.val)) = true := by
  decide +kernel

theorem candidateCertBind21 : ∀ j : Fin 8,
    (candidateCertBinding) (Fin.ofNat 384 (168+j.val)) = true := by
  decide +kernel

theorem candidateCertBind22 : ∀ j : Fin 8,
    (candidateCertBinding) (Fin.ofNat 384 (176+j.val)) = true := by
  decide +kernel

theorem candidateCertBind23 : ∀ j : Fin 8,
    (candidateCertBinding) (Fin.ofNat 384 (184+j.val)) = true := by
  decide +kernel

end Brent.Paper2.ActualCore.RankAudit
