import Brent.Paper2.CoreData.RankAuditInverse.Candidate.Input

namespace Brent.Paper2.ActualCore.RankAudit
open Brent.PackedRank

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem candidateCertLower0 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 candidateCertRows candidateCertWitness) (Fin.ofNat 348 (0+j.val)) = true := by
  decide +kernel

theorem candidateCertLower1 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 candidateCertRows candidateCertWitness) (Fin.ofNat 348 (8+j.val)) = true := by
  decide +kernel

theorem candidateCertLower2 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 candidateCertRows candidateCertWitness) (Fin.ofNat 348 (16+j.val)) = true := by
  decide +kernel

theorem candidateCertLower3 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 candidateCertRows candidateCertWitness) (Fin.ofNat 348 (24+j.val)) = true := by
  decide +kernel

theorem candidateCertLower4 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 candidateCertRows candidateCertWitness) (Fin.ofNat 348 (32+j.val)) = true := by
  decide +kernel

theorem candidateCertLower5 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 candidateCertRows candidateCertWitness) (Fin.ofNat 348 (40+j.val)) = true := by
  decide +kernel

theorem candidateCertLower6 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 candidateCertRows candidateCertWitness) (Fin.ofNat 348 (48+j.val)) = true := by
  decide +kernel

theorem candidateCertLower7 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 candidateCertRows candidateCertWitness) (Fin.ofNat 348 (56+j.val)) = true := by
  decide +kernel

end Brent.Paper2.ActualCore.RankAudit
