import Brent.Paper2.CoreData.RankAuditInverse.Raw.Input

namespace Brent.Paper2.ActualCore.RankAudit
open Brent.PackedRank

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem rawCertBind8 : ∀ j : Fin 8,
    (rawCertBinding) (Fin.ofNat 384 (64+j.val)) = true := by
  decide +kernel

theorem rawCertBind9 : ∀ j : Fin 8,
    (rawCertBinding) (Fin.ofNat 384 (72+j.val)) = true := by
  decide +kernel

theorem rawCertBind10 : ∀ j : Fin 8,
    (rawCertBinding) (Fin.ofNat 384 (80+j.val)) = true := by
  decide +kernel

theorem rawCertBind11 : ∀ j : Fin 8,
    (rawCertBinding) (Fin.ofNat 384 (88+j.val)) = true := by
  decide +kernel

theorem rawCertBind12 : ∀ j : Fin 8,
    (rawCertBinding) (Fin.ofNat 384 (96+j.val)) = true := by
  decide +kernel

theorem rawCertBind13 : ∀ j : Fin 8,
    (rawCertBinding) (Fin.ofNat 384 (104+j.val)) = true := by
  decide +kernel

theorem rawCertBind14 : ∀ j : Fin 8,
    (rawCertBinding) (Fin.ofNat 384 (112+j.val)) = true := by
  decide +kernel

theorem rawCertBind15 : ∀ j : Fin 8,
    (rawCertBinding) (Fin.ofNat 384 (120+j.val)) = true := by
  decide +kernel

end Brent.Paper2.ActualCore.RankAudit
