import Brent.Paper2.CoreData.RankAuditInverse.Candidate.Input

namespace Brent.Paper2.ActualCore.RankAudit
open Brent.PackedRank

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem candidateCertUpper0 : ∀ j : Fin 8,
    (RowSpan.checkRow candidateCertPacked candidateCertWitness.select candidateCertCoeff) (Fin.ofNat 384 (0+j.val)) = true := by
  decide +kernel

theorem candidateCertUpper1 : ∀ j : Fin 8,
    (RowSpan.checkRow candidateCertPacked candidateCertWitness.select candidateCertCoeff) (Fin.ofNat 384 (8+j.val)) = true := by
  decide +kernel

theorem candidateCertUpper2 : ∀ j : Fin 8,
    (RowSpan.checkRow candidateCertPacked candidateCertWitness.select candidateCertCoeff) (Fin.ofNat 384 (16+j.val)) = true := by
  decide +kernel

theorem candidateCertUpper3 : ∀ j : Fin 8,
    (RowSpan.checkRow candidateCertPacked candidateCertWitness.select candidateCertCoeff) (Fin.ofNat 384 (24+j.val)) = true := by
  decide +kernel

theorem candidateCertUpper4 : ∀ j : Fin 8,
    (RowSpan.checkRow candidateCertPacked candidateCertWitness.select candidateCertCoeff) (Fin.ofNat 384 (32+j.val)) = true := by
  decide +kernel

theorem candidateCertUpper5 : ∀ j : Fin 8,
    (RowSpan.checkRow candidateCertPacked candidateCertWitness.select candidateCertCoeff) (Fin.ofNat 384 (40+j.val)) = true := by
  decide +kernel

theorem candidateCertUpper6 : ∀ j : Fin 8,
    (RowSpan.checkRow candidateCertPacked candidateCertWitness.select candidateCertCoeff) (Fin.ofNat 384 (48+j.val)) = true := by
  decide +kernel

theorem candidateCertUpper7 : ∀ j : Fin 8,
    (RowSpan.checkRow candidateCertPacked candidateCertWitness.select candidateCertCoeff) (Fin.ofNat 384 (56+j.val)) = true := by
  decide +kernel

end Brent.Paper2.ActualCore.RankAudit
