import Brent.Paper2.CoreData.RankAuditInverse.Candidate.Input

namespace Brent.Paper2.ActualCore.RankAudit
open Brent.PackedRank

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem candidateCertUpper8 : ∀ j : Fin 8,
    (RowSpan.checkRow candidateCertPacked candidateCertWitness.select candidateCertCoeff) (Fin.ofNat 384 (64+j.val)) = true := by
  decide +kernel

theorem candidateCertUpper9 : ∀ j : Fin 8,
    (RowSpan.checkRow candidateCertPacked candidateCertWitness.select candidateCertCoeff) (Fin.ofNat 384 (72+j.val)) = true := by
  decide +kernel

theorem candidateCertUpper10 : ∀ j : Fin 8,
    (RowSpan.checkRow candidateCertPacked candidateCertWitness.select candidateCertCoeff) (Fin.ofNat 384 (80+j.val)) = true := by
  decide +kernel

theorem candidateCertUpper11 : ∀ j : Fin 8,
    (RowSpan.checkRow candidateCertPacked candidateCertWitness.select candidateCertCoeff) (Fin.ofNat 384 (88+j.val)) = true := by
  decide +kernel

theorem candidateCertUpper12 : ∀ j : Fin 8,
    (RowSpan.checkRow candidateCertPacked candidateCertWitness.select candidateCertCoeff) (Fin.ofNat 384 (96+j.val)) = true := by
  decide +kernel

theorem candidateCertUpper13 : ∀ j : Fin 8,
    (RowSpan.checkRow candidateCertPacked candidateCertWitness.select candidateCertCoeff) (Fin.ofNat 384 (104+j.val)) = true := by
  decide +kernel

theorem candidateCertUpper14 : ∀ j : Fin 8,
    (RowSpan.checkRow candidateCertPacked candidateCertWitness.select candidateCertCoeff) (Fin.ofNat 384 (112+j.val)) = true := by
  decide +kernel

theorem candidateCertUpper15 : ∀ j : Fin 8,
    (RowSpan.checkRow candidateCertPacked candidateCertWitness.select candidateCertCoeff) (Fin.ofNat 384 (120+j.val)) = true := by
  decide +kernel

end Brent.Paper2.ActualCore.RankAudit
