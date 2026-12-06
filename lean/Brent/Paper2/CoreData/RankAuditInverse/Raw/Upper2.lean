import Brent.Paper2.CoreData.RankAuditInverse.Raw.Input

namespace Brent.Paper2.ActualCore.RankAudit
open Brent.PackedRank

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem rawCertUpper16 : ∀ j : Fin 8,
    (RowSpan.checkRow rawCertPacked rawCertWitness.select rawCertCoeff) (Fin.ofNat 384 (128+j.val)) = true := by
  decide +kernel

theorem rawCertUpper17 : ∀ j : Fin 8,
    (RowSpan.checkRow rawCertPacked rawCertWitness.select rawCertCoeff) (Fin.ofNat 384 (136+j.val)) = true := by
  decide +kernel

theorem rawCertUpper18 : ∀ j : Fin 8,
    (RowSpan.checkRow rawCertPacked rawCertWitness.select rawCertCoeff) (Fin.ofNat 384 (144+j.val)) = true := by
  decide +kernel

theorem rawCertUpper19 : ∀ j : Fin 8,
    (RowSpan.checkRow rawCertPacked rawCertWitness.select rawCertCoeff) (Fin.ofNat 384 (152+j.val)) = true := by
  decide +kernel

theorem rawCertUpper20 : ∀ j : Fin 8,
    (RowSpan.checkRow rawCertPacked rawCertWitness.select rawCertCoeff) (Fin.ofNat 384 (160+j.val)) = true := by
  decide +kernel

theorem rawCertUpper21 : ∀ j : Fin 8,
    (RowSpan.checkRow rawCertPacked rawCertWitness.select rawCertCoeff) (Fin.ofNat 384 (168+j.val)) = true := by
  decide +kernel

theorem rawCertUpper22 : ∀ j : Fin 8,
    (RowSpan.checkRow rawCertPacked rawCertWitness.select rawCertCoeff) (Fin.ofNat 384 (176+j.val)) = true := by
  decide +kernel

theorem rawCertUpper23 : ∀ j : Fin 8,
    (RowSpan.checkRow rawCertPacked rawCertWitness.select rawCertCoeff) (Fin.ofNat 384 (184+j.val)) = true := by
  decide +kernel

end Brent.Paper2.ActualCore.RankAudit
