import Brent.Paper2.Residual.ActualAnchorNaturalMinorProduct

/-! Bounded kernel arithmetic for physical-minor product rows 169 through 171. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalProduct

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem row_169 : ∀ j : Fin 172,
    value 169 j % 3943 = if (169 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_170 : ∀ j : Fin 172,
    value 170 j % 3943 = if (170 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_171 : ∀ j : Fin 172,
    value 171 j % 3943 = if (171 : Fin 172) = j then 1 else 0 := by
  decide +kernel

theorem rows_169_171 (i : Fin 3) : ∀ j : Fin 172,
    value (Fin.ofNat 172 (i.val + 169)) j % 3943 =
      if (Fin.ofNat 172 (i.val + 169)) = j then 1 else 0 := by
  intro j
  exact (Fin.cases (motive := fun k : Fin 3 => value (Fin.ofNat 172 (k.val + 169)) j % 3943 = if (Fin.ofNat 172 (k.val + 169)) = j then 1 else 0) (row_169 j) (Fin.cases (motive := fun k : Fin 2 => value (Fin.ofNat 172 (k.val + 170)) j % 3943 = if (Fin.ofNat 172 (k.val + 170)) = j then 1 else 0) (row_170 j) (Fin.cases (motive := fun k : Fin 1 => value (Fin.ofNat 172 (k.val + 171)) j % 3943 = if (Fin.ofNat 172 (k.val + 171)) = j then 1 else 0) (row_171 j) (fun z : Fin 0 => Fin.elim0 z)))) i

end Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalProduct
