import Brent.Paper2.CoreData.RankAuditInverse.Raw.Input

namespace Brent.Paper2.ActualCore.RankAudit
open Brent.PackedRank

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem rawCertLower40 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 rawCertRows rawCertWitness) (Fin.ofNat 350 (320+j.val)) = true := by
  decide +kernel

theorem rawCertLower41 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 rawCertRows rawCertWitness) (Fin.ofNat 350 (328+j.val)) = true := by
  decide +kernel

theorem rawCertLower42 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 rawCertRows rawCertWitness) (Fin.ofNat 350 (336+j.val)) = true := by
  decide +kernel

theorem rawCertLower43 : ∀ j : Fin 8,
    (RightInverse.checkRow 3 rawCertRows rawCertWitness) (Fin.ofNat 350 (344+j.val)) = true := by
  decide +kernel

end Brent.Paper2.ActualCore.RankAudit
