import Brent.Paper2.CoreData.RankAuditInverse.Raw.Input

namespace Brent.Paper2.ActualCore.RankAudit
open Brent.PackedRank

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem rawCertLower16 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 rawCertRows rawCertWitness) (Fin.ofNat 350 (128+j.val)) = true := by
  decide +kernel

theorem rawCertLower17 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 rawCertRows rawCertWitness) (Fin.ofNat 350 (136+j.val)) = true := by
  decide +kernel

theorem rawCertLower18 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 rawCertRows rawCertWitness) (Fin.ofNat 350 (144+j.val)) = true := by
  decide +kernel

theorem rawCertLower19 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 rawCertRows rawCertWitness) (Fin.ofNat 350 (152+j.val)) = true := by
  decide +kernel

theorem rawCertLower20 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 rawCertRows rawCertWitness) (Fin.ofNat 350 (160+j.val)) = true := by
  decide +kernel

theorem rawCertLower21 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 rawCertRows rawCertWitness) (Fin.ofNat 350 (168+j.val)) = true := by
  decide +kernel

theorem rawCertLower22 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 rawCertRows rawCertWitness) (Fin.ofNat 350 (176+j.val)) = true := by
  decide +kernel

theorem rawCertLower23 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 rawCertRows rawCertWitness) (Fin.ofNat 350 (184+j.val)) = true := by
  decide +kernel

end Brent.Paper2.ActualCore.RankAudit
