import Brent.Paper2.CoreData.RankAuditInverse.Raw.Input

namespace Brent.Paper2.ActualCore.RankAudit
open Brent.PackedRank

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem rawCertLower32 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 rawCertRows rawCertWitness) (Fin.ofNat 350 (256+j.val)) = true := by
  decide +kernel

theorem rawCertLower33 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 rawCertRows rawCertWitness) (Fin.ofNat 350 (264+j.val)) = true := by
  decide +kernel

theorem rawCertLower34 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 rawCertRows rawCertWitness) (Fin.ofNat 350 (272+j.val)) = true := by
  decide +kernel

theorem rawCertLower35 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 rawCertRows rawCertWitness) (Fin.ofNat 350 (280+j.val)) = true := by
  decide +kernel

theorem rawCertLower36 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 rawCertRows rawCertWitness) (Fin.ofNat 350 (288+j.val)) = true := by
  decide +kernel

theorem rawCertLower37 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 rawCertRows rawCertWitness) (Fin.ofNat 350 (296+j.val)) = true := by
  decide +kernel

theorem rawCertLower38 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 rawCertRows rawCertWitness) (Fin.ofNat 350 (304+j.val)) = true := by
  decide +kernel

theorem rawCertLower39 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 rawCertRows rawCertWitness) (Fin.ofNat 350 (312+j.val)) = true := by
  decide +kernel

end Brent.Paper2.ActualCore.RankAudit
