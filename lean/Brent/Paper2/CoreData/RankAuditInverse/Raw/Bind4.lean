import Brent.Paper2.CoreData.RankAuditInverse.Raw.Input

namespace Brent.Paper2.ActualCore.RankAudit
open Brent.PackedRank

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem rawCertBind32 : ∀ j : Fin 8,
    (rawCertBinding) (Fin.ofNat 384 (256+j.val)) = true := by
  decide +kernel

theorem rawCertBind33 : ∀ j : Fin 8,
    (rawCertBinding) (Fin.ofNat 384 (264+j.val)) = true := by
  decide +kernel

theorem rawCertBind34 : ∀ j : Fin 8,
    (rawCertBinding) (Fin.ofNat 384 (272+j.val)) = true := by
  decide +kernel

theorem rawCertBind35 : ∀ j : Fin 8,
    (rawCertBinding) (Fin.ofNat 384 (280+j.val)) = true := by
  decide +kernel

theorem rawCertBind36 : ∀ j : Fin 8,
    (rawCertBinding) (Fin.ofNat 384 (288+j.val)) = true := by
  decide +kernel

theorem rawCertBind37 : ∀ j : Fin 8,
    (rawCertBinding) (Fin.ofNat 384 (296+j.val)) = true := by
  decide +kernel

theorem rawCertBind38 : ∀ j : Fin 8,
    (rawCertBinding) (Fin.ofNat 384 (304+j.val)) = true := by
  decide +kernel

theorem rawCertBind39 : ∀ j : Fin 8,
    (rawCertBinding) (Fin.ofNat 384 (312+j.val)) = true := by
  decide +kernel

end Brent.Paper2.ActualCore.RankAudit
