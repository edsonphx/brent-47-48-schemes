import Brent.Paper2.CoreData.RankAuditInverse.Raw.Input

namespace Brent.Paper2.ActualCore.RankAudit
open Brent.PackedRank

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem rawCertLower8 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 rawCertRows rawCertWitness) (Fin.ofNat 350 (64+j.val)) = true := by
  decide +kernel

theorem rawCertLower9 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 rawCertRows rawCertWitness) (Fin.ofNat 350 (72+j.val)) = true := by
  decide +kernel

theorem rawCertLower10 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 rawCertRows rawCertWitness) (Fin.ofNat 350 (80+j.val)) = true := by
  decide +kernel

theorem rawCertLower11 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 rawCertRows rawCertWitness) (Fin.ofNat 350 (88+j.val)) = true := by
  decide +kernel

theorem rawCertLower12 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 rawCertRows rawCertWitness) (Fin.ofNat 350 (96+j.val)) = true := by
  decide +kernel

theorem rawCertLower13 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 rawCertRows rawCertWitness) (Fin.ofNat 350 (104+j.val)) = true := by
  decide +kernel

theorem rawCertLower14 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 rawCertRows rawCertWitness) (Fin.ofNat 350 (112+j.val)) = true := by
  decide +kernel

theorem rawCertLower15 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 rawCertRows rawCertWitness) (Fin.ofNat 350 (120+j.val)) = true := by
  decide +kernel

end Brent.Paper2.ActualCore.RankAudit
