import Brent.Paper2.Residual.ActualAnchorNaturalMinorProduct

/-! Kernel arithmetic for rows 1 through 8, without Mathlib imports. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalProduct

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem row_1 : ∀ j : Fin 172,
    value 1 j % 3943 = if (1 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_2 : ∀ j : Fin 172,
    value 2 j % 3943 = if (2 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_3 : ∀ j : Fin 172,
    value 3 j % 3943 = if (3 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_4 : ∀ j : Fin 172,
    value 4 j % 3943 = if (4 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_5 : ∀ j : Fin 172,
    value 5 j % 3943 = if (5 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_6 : ∀ j : Fin 172,
    value 6 j % 3943 = if (6 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_7 : ∀ j : Fin 172,
    value 7 j % 3943 = if (7 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_8 : ∀ j : Fin 172,
    value 8 j % 3943 = if (8 : Fin 172) = j then 1 else 0 := by
  decide +kernel

theorem rows_1_8 (i : Fin 8) : ∀ j : Fin 172,
    value (Fin.ofNat 172 (i.val + 1)) j % 3943 =
      if (Fin.ofNat 172 (i.val + 1)) = j then 1 else 0 := by
  intro j
  exact (Fin.cases (motive := fun k : Fin 8 => value (Fin.ofNat 172 (k.val + 1)) j % 3943 = if (Fin.ofNat 172 (k.val + 1)) = j then 1 else 0) (row_1 j) (Fin.cases (motive := fun k : Fin 7 => value (Fin.ofNat 172 (k.val + 2)) j % 3943 = if (Fin.ofNat 172 (k.val + 2)) = j then 1 else 0) (row_2 j) (Fin.cases (motive := fun k : Fin 6 => value (Fin.ofNat 172 (k.val + 3)) j % 3943 = if (Fin.ofNat 172 (k.val + 3)) = j then 1 else 0) (row_3 j) (Fin.cases (motive := fun k : Fin 5 => value (Fin.ofNat 172 (k.val + 4)) j % 3943 = if (Fin.ofNat 172 (k.val + 4)) = j then 1 else 0) (row_4 j) (Fin.cases (motive := fun k : Fin 4 => value (Fin.ofNat 172 (k.val + 5)) j % 3943 = if (Fin.ofNat 172 (k.val + 5)) = j then 1 else 0) (row_5 j) (Fin.cases (motive := fun k : Fin 3 => value (Fin.ofNat 172 (k.val + 6)) j % 3943 = if (Fin.ofNat 172 (k.val + 6)) = j then 1 else 0) (row_6 j) (Fin.cases (motive := fun k : Fin 2 => value (Fin.ofNat 172 (k.val + 7)) j % 3943 = if (Fin.ofNat 172 (k.val + 7)) = j then 1 else 0) (row_7 j) (Fin.cases (motive := fun k : Fin 1 => value (Fin.ofNat 172 (k.val + 8)) j % 3943 = if (Fin.ofNat 172 (k.val + 8)) = j then 1 else 0) (row_8 j) (fun z : Fin 0 => Fin.elim0 z))))))))) i

end Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalProduct
