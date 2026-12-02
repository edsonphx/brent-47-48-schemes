import Brent.Paper2.Residual.ActualAnchorNaturalMinorProduct

/-! Bounded kernel arithmetic for physical-minor product rows 57 through 64. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalProduct

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem row_57 : ∀ j : Fin 172,
    value 57 j % 3943 = if (57 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_58 : ∀ j : Fin 172,
    value 58 j % 3943 = if (58 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_59 : ∀ j : Fin 172,
    value 59 j % 3943 = if (59 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_60 : ∀ j : Fin 172,
    value 60 j % 3943 = if (60 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_61 : ∀ j : Fin 172,
    value 61 j % 3943 = if (61 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_62 : ∀ j : Fin 172,
    value 62 j % 3943 = if (62 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_63 : ∀ j : Fin 172,
    value 63 j % 3943 = if (63 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_64 : ∀ j : Fin 172,
    value 64 j % 3943 = if (64 : Fin 172) = j then 1 else 0 := by
  decide +kernel

theorem rows_57_64 (i : Fin 8) : ∀ j : Fin 172,
    value (Fin.ofNat 172 (i.val + 57)) j % 3943 =
      if (Fin.ofNat 172 (i.val + 57)) = j then 1 else 0 := by
  intro j
  exact (Fin.cases (motive := fun k : Fin 8 => value (Fin.ofNat 172 (k.val + 57)) j % 3943 = if (Fin.ofNat 172 (k.val + 57)) = j then 1 else 0) (row_57 j) (Fin.cases (motive := fun k : Fin 7 => value (Fin.ofNat 172 (k.val + 58)) j % 3943 = if (Fin.ofNat 172 (k.val + 58)) = j then 1 else 0) (row_58 j) (Fin.cases (motive := fun k : Fin 6 => value (Fin.ofNat 172 (k.val + 59)) j % 3943 = if (Fin.ofNat 172 (k.val + 59)) = j then 1 else 0) (row_59 j) (Fin.cases (motive := fun k : Fin 5 => value (Fin.ofNat 172 (k.val + 60)) j % 3943 = if (Fin.ofNat 172 (k.val + 60)) = j then 1 else 0) (row_60 j) (Fin.cases (motive := fun k : Fin 4 => value (Fin.ofNat 172 (k.val + 61)) j % 3943 = if (Fin.ofNat 172 (k.val + 61)) = j then 1 else 0) (row_61 j) (Fin.cases (motive := fun k : Fin 3 => value (Fin.ofNat 172 (k.val + 62)) j % 3943 = if (Fin.ofNat 172 (k.val + 62)) = j then 1 else 0) (row_62 j) (Fin.cases (motive := fun k : Fin 2 => value (Fin.ofNat 172 (k.val + 63)) j % 3943 = if (Fin.ofNat 172 (k.val + 63)) = j then 1 else 0) (row_63 j) (Fin.cases (motive := fun k : Fin 1 => value (Fin.ofNat 172 (k.val + 64)) j % 3943 = if (Fin.ofNat 172 (k.val + 64)) = j then 1 else 0) (row_64 j) (fun z : Fin 0 => Fin.elim0 z))))))))) i

end Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalProduct
