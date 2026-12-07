import Brent.Paper2.CoreData.RankAuditInverse.Raw.Input

namespace Brent.Paper2.ActualCore.RankAudit
open Brent.PackedRank

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem rawCertBind16 : ∀ j : Fin 8,
    (rawCertBinding) (Fin.ofNat 384 (128+j.val)) = true := by
  decide +kernel

theorem rawCertBind17 : ∀ j : Fin 8,
    (rawCertBinding) (Fin.ofNat 384 (136+j.val)) = true := by
  decide +kernel

theorem rawCertBind18 : ∀ j : Fin 8,
    (rawCertBinding) (Fin.ofNat 384 (144+j.val)) = true := by
  decide +kernel

theorem rawCertBind19 : ∀ j : Fin 8,
    (rawCertBinding) (Fin.ofNat 384 (152+j.val)) = true := by
  decide +kernel

theorem rawCertBind20 : ∀ j : Fin 8,
    (rawCertBinding) (Fin.ofNat 384 (160+j.val)) = true := by
  decide +kernel

theorem rawCertBind21 : ∀ j : Fin 8,
    (rawCertBinding) (Fin.ofNat 384 (168+j.val)) = true := by
  decide +kernel

theorem rawCertBind22 : ∀ j : Fin 8,
    (rawCertBinding) (Fin.ofNat 384 (176+j.val)) = true := by
  decide +kernel

theorem rawCertBind23 : ∀ j : Fin 8,
    (rawCertBinding) (Fin.ofNat 384 (184+j.val)) = true := by
  decide +kernel

end Brent.Paper2.ActualCore.RankAudit
