import Brent.Paper2.CoreData.RankAuditInverse.Candidate.Input

namespace Brent.Paper2.ActualCore.RankAudit
open Brent.PackedRank

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem candidateCertLower24 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 candidateCertRows candidateCertWitness) (Fin.ofNat 348 (192+j.val)) = true := by
  decide +kernel

theorem candidateCertLower25 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 candidateCertRows candidateCertWitness) (Fin.ofNat 348 (200+j.val)) = true := by
  decide +kernel

theorem candidateCertLower26 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 candidateCertRows candidateCertWitness) (Fin.ofNat 348 (208+j.val)) = true := by
  decide +kernel

theorem candidateCertLower27 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 candidateCertRows candidateCertWitness) (Fin.ofNat 348 (216+j.val)) = true := by
  decide +kernel

theorem candidateCertLower28 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 candidateCertRows candidateCertWitness) (Fin.ofNat 348 (224+j.val)) = true := by
  decide +kernel

theorem candidateCertLower29 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 candidateCertRows candidateCertWitness) (Fin.ofNat 348 (232+j.val)) = true := by
  decide +kernel

theorem candidateCertLower30 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 candidateCertRows candidateCertWitness) (Fin.ofNat 348 (240+j.val)) = true := by
  decide +kernel

theorem candidateCertLower31 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 candidateCertRows candidateCertWitness) (Fin.ofNat 348 (248+j.val)) = true := by
  decide +kernel

end Brent.Paper2.ActualCore.RankAudit
