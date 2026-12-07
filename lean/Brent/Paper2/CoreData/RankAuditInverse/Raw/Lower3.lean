import Brent.Paper2.CoreData.RankAuditInverse.Raw.Input

namespace Brent.Paper2.ActualCore.RankAudit
open Brent.PackedRank

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem rawCertLower24 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 rawCertRows rawCertWitness) (Fin.ofNat 350 (192+j.val)) = true := by
  decide +kernel

theorem rawCertLower25 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 rawCertRows rawCertWitness) (Fin.ofNat 350 (200+j.val)) = true := by
  decide +kernel

theorem rawCertLower26 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 rawCertRows rawCertWitness) (Fin.ofNat 350 (208+j.val)) = true := by
  decide +kernel

theorem rawCertLower27 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 rawCertRows rawCertWitness) (Fin.ofNat 350 (216+j.val)) = true := by
  decide +kernel

theorem rawCertLower28 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 rawCertRows rawCertWitness) (Fin.ofNat 350 (224+j.val)) = true := by
  decide +kernel

theorem rawCertLower29 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 rawCertRows rawCertWitness) (Fin.ofNat 350 (232+j.val)) = true := by
  decide +kernel

theorem rawCertLower30 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 rawCertRows rawCertWitness) (Fin.ofNat 350 (240+j.val)) = true := by
  decide +kernel

theorem rawCertLower31 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 rawCertRows rawCertWitness) (Fin.ofNat 350 (248+j.val)) = true := by
  decide +kernel

end Brent.Paper2.ActualCore.RankAudit
