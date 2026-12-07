import Brent.Paper2.CoreData.RankAuditInverse.Raw.Input

namespace Brent.Paper2.ActualCore.RankAudit
open Brent.PackedRank

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem rawCertBind24 : ∀ j : Fin 8,
    (rawCertBinding) (Fin.ofNat 384 (192+j.val)) = true := by
  decide +kernel

theorem rawCertBind25 : ∀ j : Fin 8,
    (rawCertBinding) (Fin.ofNat 384 (200+j.val)) = true := by
  decide +kernel

theorem rawCertBind26 : ∀ j : Fin 8,
    (rawCertBinding) (Fin.ofNat 384 (208+j.val)) = true := by
  decide +kernel

theorem rawCertBind27 : ∀ j : Fin 8,
    (rawCertBinding) (Fin.ofNat 384 (216+j.val)) = true := by
  decide +kernel

theorem rawCertBind28 : ∀ j : Fin 8,
    (rawCertBinding) (Fin.ofNat 384 (224+j.val)) = true := by
  decide +kernel

theorem rawCertBind29 : ∀ j : Fin 8,
    (rawCertBinding) (Fin.ofNat 384 (232+j.val)) = true := by
  decide +kernel

theorem rawCertBind30 : ∀ j : Fin 8,
    (rawCertBinding) (Fin.ofNat 384 (240+j.val)) = true := by
  decide +kernel

theorem rawCertBind31 : ∀ j : Fin 8,
    (rawCertBinding) (Fin.ofNat 384 (248+j.val)) = true := by
  decide +kernel

end Brent.Paper2.ActualCore.RankAudit
