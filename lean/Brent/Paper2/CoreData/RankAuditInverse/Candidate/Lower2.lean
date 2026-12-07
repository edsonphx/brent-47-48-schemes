import Brent.Paper2.CoreData.RankAuditInverse.Candidate.Input

namespace Brent.Paper2.ActualCore.RankAudit
open Brent.PackedRank

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem candidateCertLower16 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 candidateCertRows candidateCertWitness) (Fin.ofNat 348 (128+j.val)) = true := by
  decide +kernel

theorem candidateCertLower17 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 candidateCertRows candidateCertWitness) (Fin.ofNat 348 (136+j.val)) = true := by
  decide +kernel

theorem candidateCertLower18 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 candidateCertRows candidateCertWitness) (Fin.ofNat 348 (144+j.val)) = true := by
  decide +kernel

theorem candidateCertLower19 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 candidateCertRows candidateCertWitness) (Fin.ofNat 348 (152+j.val)) = true := by
  decide +kernel

theorem candidateCertLower20 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 candidateCertRows candidateCertWitness) (Fin.ofNat 348 (160+j.val)) = true := by
  decide +kernel

theorem candidateCertLower21 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 candidateCertRows candidateCertWitness) (Fin.ofNat 348 (168+j.val)) = true := by
  decide +kernel

theorem candidateCertLower22 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 candidateCertRows candidateCertWitness) (Fin.ofNat 348 (176+j.val)) = true := by
  decide +kernel

theorem candidateCertLower23 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 candidateCertRows candidateCertWitness) (Fin.ofNat 348 (184+j.val)) = true := by
  decide +kernel

end Brent.Paper2.ActualCore.RankAudit
