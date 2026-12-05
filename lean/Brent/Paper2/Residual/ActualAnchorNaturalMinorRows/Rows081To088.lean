import Brent.Paper2.Residual.ActualAnchorNaturalMinorProduct

/-! Bounded kernel arithmetic for physical-minor product rows 81 through 88. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalProduct

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem row_81 : ∀ j : Fin 172,
    value 81 j % 3943 = if (81 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_82 : ∀ j : Fin 172,
    value 82 j % 3943 = if (82 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_83 : ∀ j : Fin 172,
    value 83 j % 3943 = if (83 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_84 : ∀ j : Fin 172,
    value 84 j % 3943 = if (84 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_85 : ∀ j : Fin 172,
    value 85 j % 3943 = if (85 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_86 : ∀ j : Fin 172,
    value 86 j % 3943 = if (86 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_87 : ∀ j : Fin 172,
    value 87 j % 3943 = if (87 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_88 : ∀ j : Fin 172,
    value 88 j % 3943 = if (88 : Fin 172) = j then 1 else 0 := by
  decide +kernel

theorem rows_81_88 (i : Fin 8) : ∀ j : Fin 172,
    value (Fin.ofNat 172 (i.val + 81)) j % 3943 =
      if (Fin.ofNat 172 (i.val + 81)) = j then 1 else 0 := by
  intro j
  exact (Fin.cases (motive := fun k : Fin 8 => value (Fin.ofNat 172 (k.val + 81)) j % 3943 = if (Fin.ofNat 172 (k.val + 81)) = j then 1 else 0) (row_81 j) (Fin.cases (motive := fun k : Fin 7 => value (Fin.ofNat 172 (k.val + 82)) j % 3943 = if (Fin.ofNat 172 (k.val + 82)) = j then 1 else 0) (row_82 j) (Fin.cases (motive := fun k : Fin 6 => value (Fin.ofNat 172 (k.val + 83)) j % 3943 = if (Fin.ofNat 172 (k.val + 83)) = j then 1 else 0) (row_83 j) (Fin.cases (motive := fun k : Fin 5 => value (Fin.ofNat 172 (k.val + 84)) j % 3943 = if (Fin.ofNat 172 (k.val + 84)) = j then 1 else 0) (row_84 j) (Fin.cases (motive := fun k : Fin 4 => value (Fin.ofNat 172 (k.val + 85)) j % 3943 = if (Fin.ofNat 172 (k.val + 85)) = j then 1 else 0) (row_85 j) (Fin.cases (motive := fun k : Fin 3 => value (Fin.ofNat 172 (k.val + 86)) j % 3943 = if (Fin.ofNat 172 (k.val + 86)) = j then 1 else 0) (row_86 j) (Fin.cases (motive := fun k : Fin 2 => value (Fin.ofNat 172 (k.val + 87)) j % 3943 = if (Fin.ofNat 172 (k.val + 87)) = j then 1 else 0) (row_87 j) (Fin.cases (motive := fun k : Fin 1 => value (Fin.ofNat 172 (k.val + 88)) j % 3943 = if (Fin.ofNat 172 (k.val + 88)) = j then 1 else 0) (row_88 j) (fun z : Fin 0 => Fin.elim0 z))))))))) i

end Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalProduct
