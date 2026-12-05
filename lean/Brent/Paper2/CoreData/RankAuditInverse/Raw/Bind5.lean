import Brent.Paper2.CoreData.RankAuditInverse.Raw.Input

namespace Brent.Paper2.ActualCore.RankAudit
open Brent.PackedRank

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem rawCertBind40 : ∀ j : Fin 8,
    (rawCertBinding) (Fin.ofNat 384 (320+j.val)) = true := by
  decide +kernel

theorem rawCertBind41 : ∀ j : Fin 8,
    (rawCertBinding) (Fin.ofNat 384 (328+j.val)) = true := by
  decide +kernel

theorem rawCertBind42 : ∀ j : Fin 8,
    (rawCertBinding) (Fin.ofNat 384 (336+j.val)) = true := by
  decide +kernel

theorem rawCertBind43 : ∀ j : Fin 8,
    (rawCertBinding) (Fin.ofNat 384 (344+j.val)) = true := by
  decide +kernel

theorem rawCertBind44 : ∀ j : Fin 8,
    (rawCertBinding) (Fin.ofNat 384 (352+j.val)) = true := by
  decide +kernel

theorem rawCertBind45 : ∀ j : Fin 8,
    (rawCertBinding) (Fin.ofNat 384 (360+j.val)) = true := by
  decide +kernel

theorem rawCertBind46 : ∀ j : Fin 8,
    (rawCertBinding) (Fin.ofNat 384 (368+j.val)) = true := by
  decide +kernel

theorem rawCertBind47 : ∀ j : Fin 8,
    (rawCertBinding) (Fin.ofNat 384 (376+j.val)) = true := by
  decide +kernel

end Brent.Paper2.ActualCore.RankAudit
