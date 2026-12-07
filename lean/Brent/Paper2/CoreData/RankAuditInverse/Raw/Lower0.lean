import Brent.Paper2.CoreData.RankAuditInverse.Raw.Input

namespace Brent.Paper2.ActualCore.RankAudit
open Brent.PackedRank

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem rawCertLower0 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 rawCertRows rawCertWitness) (Fin.ofNat 350 (0+j.val)) = true := by
  decide +kernel

theorem rawCertLower1 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 rawCertRows rawCertWitness) (Fin.ofNat 350 (8+j.val)) = true := by
  decide +kernel

theorem rawCertLower2 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 rawCertRows rawCertWitness) (Fin.ofNat 350 (16+j.val)) = true := by
  decide +kernel

theorem rawCertLower3 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 rawCertRows rawCertWitness) (Fin.ofNat 350 (24+j.val)) = true := by
  decide +kernel

theorem rawCertLower4 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 rawCertRows rawCertWitness) (Fin.ofNat 350 (32+j.val)) = true := by
  decide +kernel

theorem rawCertLower5 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 rawCertRows rawCertWitness) (Fin.ofNat 350 (40+j.val)) = true := by
  decide +kernel

theorem rawCertLower6 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 rawCertRows rawCertWitness) (Fin.ofNat 350 (48+j.val)) = true := by
  decide +kernel

theorem rawCertLower7 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 rawCertRows rawCertWitness) (Fin.ofNat 350 (56+j.val)) = true := by
  decide +kernel

end Brent.Paper2.ActualCore.RankAudit
