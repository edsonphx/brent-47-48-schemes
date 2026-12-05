import Brent.Paper2.CoreData.RankAuditInverse.Candidate.Input

namespace Brent.Paper2.ActualCore.RankAudit
open Brent.PackedRank

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem candidateCertLower32 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 candidateCertRows candidateCertWitness) (Fin.ofNat 348 (256+j.val)) = true := by
  decide +kernel

theorem candidateCertLower33 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 candidateCertRows candidateCertWitness) (Fin.ofNat 348 (264+j.val)) = true := by
  decide +kernel

theorem candidateCertLower34 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 candidateCertRows candidateCertWitness) (Fin.ofNat 348 (272+j.val)) = true := by
  decide +kernel

theorem candidateCertLower35 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 candidateCertRows candidateCertWitness) (Fin.ofNat 348 (280+j.val)) = true := by
  decide +kernel

theorem candidateCertLower36 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 candidateCertRows candidateCertWitness) (Fin.ofNat 348 (288+j.val)) = true := by
  decide +kernel

theorem candidateCertLower37 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 candidateCertRows candidateCertWitness) (Fin.ofNat 348 (296+j.val)) = true := by
  decide +kernel

theorem candidateCertLower38 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 candidateCertRows candidateCertWitness) (Fin.ofNat 348 (304+j.val)) = true := by
  decide +kernel

theorem candidateCertLower39 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 candidateCertRows candidateCertWitness) (Fin.ofNat 348 (312+j.val)) = true := by
  decide +kernel

end Brent.Paper2.ActualCore.RankAudit
