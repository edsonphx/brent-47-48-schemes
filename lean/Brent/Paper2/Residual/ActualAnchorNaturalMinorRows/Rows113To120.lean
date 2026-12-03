import Brent.Paper2.Residual.ActualAnchorNaturalMinorProduct

/-! Bounded kernel arithmetic for physical-minor product rows 113 through 120. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalProduct

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem row_113 : ∀ j : Fin 172,
    value 113 j % 3943 = if (113 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_114 : ∀ j : Fin 172,
    value 114 j % 3943 = if (114 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_115 : ∀ j : Fin 172,
    value 115 j % 3943 = if (115 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_116 : ∀ j : Fin 172,
    value 116 j % 3943 = if (116 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_117 : ∀ j : Fin 172,
    value 117 j % 3943 = if (117 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_118 : ∀ j : Fin 172,
    value 118 j % 3943 = if (118 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_119 : ∀ j : Fin 172,
    value 119 j % 3943 = if (119 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_120 : ∀ j : Fin 172,
    value 120 j % 3943 = if (120 : Fin 172) = j then 1 else 0 := by
  decide +kernel

theorem rows_113_120 (i : Fin 8) : ∀ j : Fin 172,
    value (Fin.ofNat 172 (i.val + 113)) j % 3943 =
      if (Fin.ofNat 172 (i.val + 113)) = j then 1 else 0 := by
  intro j
  exact (Fin.cases (motive := fun k : Fin 8 => value (Fin.ofNat 172 (k.val + 113)) j % 3943 = if (Fin.ofNat 172 (k.val + 113)) = j then 1 else 0) (row_113 j) (Fin.cases (motive := fun k : Fin 7 => value (Fin.ofNat 172 (k.val + 114)) j % 3943 = if (Fin.ofNat 172 (k.val + 114)) = j then 1 else 0) (row_114 j) (Fin.cases (motive := fun k : Fin 6 => value (Fin.ofNat 172 (k.val + 115)) j % 3943 = if (Fin.ofNat 172 (k.val + 115)) = j then 1 else 0) (row_115 j) (Fin.cases (motive := fun k : Fin 5 => value (Fin.ofNat 172 (k.val + 116)) j % 3943 = if (Fin.ofNat 172 (k.val + 116)) = j then 1 else 0) (row_116 j) (Fin.cases (motive := fun k : Fin 4 => value (Fin.ofNat 172 (k.val + 117)) j % 3943 = if (Fin.ofNat 172 (k.val + 117)) = j then 1 else 0) (row_117 j) (Fin.cases (motive := fun k : Fin 3 => value (Fin.ofNat 172 (k.val + 118)) j % 3943 = if (Fin.ofNat 172 (k.val + 118)) = j then 1 else 0) (row_118 j) (Fin.cases (motive := fun k : Fin 2 => value (Fin.ofNat 172 (k.val + 119)) j % 3943 = if (Fin.ofNat 172 (k.val + 119)) = j then 1 else 0) (row_119 j) (Fin.cases (motive := fun k : Fin 1 => value (Fin.ofNat 172 (k.val + 120)) j % 3943 = if (Fin.ofNat 172 (k.val + 120)) = j then 1 else 0) (row_120 j) (fun z : Fin 0 => Fin.elim0 z))))))))) i

end Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalProduct
