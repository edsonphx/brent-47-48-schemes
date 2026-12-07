import Brent.Paper2.CoreData.RankAuditInverse.Raw.Input

namespace Brent.Paper2.ActualCore.RankAudit
open Brent.PackedRank

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem rawCertUpper40 : ∀ j : Fin 8,
    (RowSpan.checkRow rawCertPacked rawCertWitness.select rawCertCoeff) (Fin.ofNat 384 (320+j.val)) = true := by
  decide +kernel

theorem rawCertUpper41 : ∀ j : Fin 8,
    (RowSpan.checkRow rawCertPacked rawCertWitness.select rawCertCoeff) (Fin.ofNat 384 (328+j.val)) = true := by
  decide +kernel

theorem rawCertUpper42 : ∀ j : Fin 8,
    (RowSpan.checkRow rawCertPacked rawCertWitness.select rawCertCoeff) (Fin.ofNat 384 (336+j.val)) = true := by
  decide +kernel

theorem rawCertUpper43 : ∀ j : Fin 8,
    (RowSpan.checkRow rawCertPacked rawCertWitness.select rawCertCoeff) (Fin.ofNat 384 (344+j.val)) = true := by
  decide +kernel

theorem rawCertUpper44 : ∀ j : Fin 8,
    (RowSpan.checkRow rawCertPacked rawCertWitness.select rawCertCoeff) (Fin.ofNat 384 (352+j.val)) = true := by
  decide +kernel

theorem rawCertUpper45 : ∀ j : Fin 8,
    (RowSpan.checkRow rawCertPacked rawCertWitness.select rawCertCoeff) (Fin.ofNat 384 (360+j.val)) = true := by
  decide +kernel

theorem rawCertUpper46 : ∀ j : Fin 8,
    (RowSpan.checkRow rawCertPacked rawCertWitness.select rawCertCoeff) (Fin.ofNat 384 (368+j.val)) = true := by
  decide +kernel

theorem rawCertUpper47 : ∀ j : Fin 8,
    (RowSpan.checkRow rawCertPacked rawCertWitness.select rawCertCoeff) (Fin.ofNat 384 (376+j.val)) = true := by
  decide +kernel

end Brent.Paper2.ActualCore.RankAudit
