import Brent.Paper2.Residual.ActualAnchorNaturalMinorProduct

/-! Bounded kernel arithmetic for physical-minor product rows 137 through 144. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalProduct

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem row_137 : ∀ j : Fin 172,
    value 137 j % 3943 = if (137 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_138 : ∀ j : Fin 172,
    value 138 j % 3943 = if (138 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_139 : ∀ j : Fin 172,
    value 139 j % 3943 = if (139 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_140 : ∀ j : Fin 172,
    value 140 j % 3943 = if (140 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_141 : ∀ j : Fin 172,
    value 141 j % 3943 = if (141 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_142 : ∀ j : Fin 172,
    value 142 j % 3943 = if (142 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_143 : ∀ j : Fin 172,
    value 143 j % 3943 = if (143 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_144 : ∀ j : Fin 172,
    value 144 j % 3943 = if (144 : Fin 172) = j then 1 else 0 := by
  decide +kernel

theorem rows_137_144 (i : Fin 8) : ∀ j : Fin 172,
    value (Fin.ofNat 172 (i.val + 137)) j % 3943 =
      if (Fin.ofNat 172 (i.val + 137)) = j then 1 else 0 := by
  intro j
  exact (Fin.cases (motive := fun k : Fin 8 => value (Fin.ofNat 172 (k.val + 137)) j % 3943 = if (Fin.ofNat 172 (k.val + 137)) = j then 1 else 0) (row_137 j) (Fin.cases (motive := fun k : Fin 7 => value (Fin.ofNat 172 (k.val + 138)) j % 3943 = if (Fin.ofNat 172 (k.val + 138)) = j then 1 else 0) (row_138 j) (Fin.cases (motive := fun k : Fin 6 => value (Fin.ofNat 172 (k.val + 139)) j % 3943 = if (Fin.ofNat 172 (k.val + 139)) = j then 1 else 0) (row_139 j) (Fin.cases (motive := fun k : Fin 5 => value (Fin.ofNat 172 (k.val + 140)) j % 3943 = if (Fin.ofNat 172 (k.val + 140)) = j then 1 else 0) (row_140 j) (Fin.cases (motive := fun k : Fin 4 => value (Fin.ofNat 172 (k.val + 141)) j % 3943 = if (Fin.ofNat 172 (k.val + 141)) = j then 1 else 0) (row_141 j) (Fin.cases (motive := fun k : Fin 3 => value (Fin.ofNat 172 (k.val + 142)) j % 3943 = if (Fin.ofNat 172 (k.val + 142)) = j then 1 else 0) (row_142 j) (Fin.cases (motive := fun k : Fin 2 => value (Fin.ofNat 172 (k.val + 143)) j % 3943 = if (Fin.ofNat 172 (k.val + 143)) = j then 1 else 0) (row_143 j) (Fin.cases (motive := fun k : Fin 1 => value (Fin.ofNat 172 (k.val + 144)) j % 3943 = if (Fin.ofNat 172 (k.val + 144)) = j then 1 else 0) (row_144 j) (fun z : Fin 0 => Fin.elim0 z))))))))) i

end Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalProduct
