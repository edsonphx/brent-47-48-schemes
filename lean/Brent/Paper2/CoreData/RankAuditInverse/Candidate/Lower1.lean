import Brent.Paper2.CoreData.RankAuditInverse.Candidate.Input

namespace Brent.Paper2.ActualCore.RankAudit
open Brent.PackedRank

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem candidateCertLower8 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 candidateCertRows candidateCertWitness) (Fin.ofNat 348 (64+j.val)) = true := by
  decide +kernel

theorem candidateCertLower9 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 candidateCertRows candidateCertWitness) (Fin.ofNat 348 (72+j.val)) = true := by
  decide +kernel

theorem candidateCertLower10 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 candidateCertRows candidateCertWitness) (Fin.ofNat 348 (80+j.val)) = true := by
  decide +kernel

theorem candidateCertLower11 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 candidateCertRows candidateCertWitness) (Fin.ofNat 348 (88+j.val)) = true := by
  decide +kernel

theorem candidateCertLower12 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 candidateCertRows candidateCertWitness) (Fin.ofNat 348 (96+j.val)) = true := by
  decide +kernel

theorem candidateCertLower13 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 candidateCertRows candidateCertWitness) (Fin.ofNat 348 (104+j.val)) = true := by
  decide +kernel

theorem candidateCertLower14 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 candidateCertRows candidateCertWitness) (Fin.ofNat 348 (112+j.val)) = true := by
  decide +kernel

theorem candidateCertLower15 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 candidateCertRows candidateCertWitness) (Fin.ofNat 348 (120+j.val)) = true := by
  decide +kernel

end Brent.Paper2.ActualCore.RankAudit
