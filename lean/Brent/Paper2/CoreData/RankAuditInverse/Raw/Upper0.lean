import Brent.Paper2.CoreData.RankAuditInverse.Raw.Input

namespace Brent.Paper2.ActualCore.RankAudit
open Brent.PackedRank

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem rawCertUpper0 : ∀ j : Fin 8,
    (RowSpan.checkRow rawCertPacked rawCertWitness.select rawCertCoeff) (Fin.ofNat 384 (0+j.val)) = true := by
  decide +kernel

theorem rawCertUpper1 : ∀ j : Fin 8,
    (RowSpan.checkRow rawCertPacked rawCertWitness.select rawCertCoeff) (Fin.ofNat 384 (8+j.val)) = true := by
  decide +kernel

theorem rawCertUpper2 : ∀ j : Fin 8,
    (RowSpan.checkRow rawCertPacked rawCertWitness.select rawCertCoeff) (Fin.ofNat 384 (16+j.val)) = true := by
  decide +kernel

theorem rawCertUpper3 : ∀ j : Fin 8,
    (RowSpan.checkRow rawCertPacked rawCertWitness.select rawCertCoeff) (Fin.ofNat 384 (24+j.val)) = true := by
  decide +kernel

theorem rawCertUpper4 : ∀ j : Fin 8,
    (RowSpan.checkRow rawCertPacked rawCertWitness.select rawCertCoeff) (Fin.ofNat 384 (32+j.val)) = true := by
  decide +kernel

theorem rawCertUpper5 : ∀ j : Fin 8,
    (RowSpan.checkRow rawCertPacked rawCertWitness.select rawCertCoeff) (Fin.ofNat 384 (40+j.val)) = true := by
  decide +kernel

theorem rawCertUpper6 : ∀ j : Fin 8,
    (RowSpan.checkRow rawCertPacked rawCertWitness.select rawCertCoeff) (Fin.ofNat 384 (48+j.val)) = true := by
  decide +kernel

theorem rawCertUpper7 : ∀ j : Fin 8,
    (RowSpan.checkRow rawCertPacked rawCertWitness.select rawCertCoeff) (Fin.ofNat 384 (56+j.val)) = true := by
  decide +kernel

end Brent.Paper2.ActualCore.RankAudit
