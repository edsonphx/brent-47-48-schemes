import Brent.Paper2.Residual.ActualAnchorNaturalMinorProduct

/-! Bounded kernel arithmetic for physical-minor product rows 49 through 56. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalProduct

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem row_49 : ∀ j : Fin 172,
    value 49 j % 3943 = if (49 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_50 : ∀ j : Fin 172,
    value 50 j % 3943 = if (50 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_51 : ∀ j : Fin 172,
    value 51 j % 3943 = if (51 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_52 : ∀ j : Fin 172,
    value 52 j % 3943 = if (52 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_53 : ∀ j : Fin 172,
    value 53 j % 3943 = if (53 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_54 : ∀ j : Fin 172,
    value 54 j % 3943 = if (54 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_55 : ∀ j : Fin 172,
    value 55 j % 3943 = if (55 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_56 : ∀ j : Fin 172,
    value 56 j % 3943 = if (56 : Fin 172) = j then 1 else 0 := by
  decide +kernel

theorem rows_49_56 (i : Fin 8) : ∀ j : Fin 172,
    value (Fin.ofNat 172 (i.val + 49)) j % 3943 =
      if (Fin.ofNat 172 (i.val + 49)) = j then 1 else 0 := by
  intro j
  exact (Fin.cases (motive := fun k : Fin 8 => value (Fin.ofNat 172 (k.val + 49)) j % 3943 = if (Fin.ofNat 172 (k.val + 49)) = j then 1 else 0) (row_49 j) (Fin.cases (motive := fun k : Fin 7 => value (Fin.ofNat 172 (k.val + 50)) j % 3943 = if (Fin.ofNat 172 (k.val + 50)) = j then 1 else 0) (row_50 j) (Fin.cases (motive := fun k : Fin 6 => value (Fin.ofNat 172 (k.val + 51)) j % 3943 = if (Fin.ofNat 172 (k.val + 51)) = j then 1 else 0) (row_51 j) (Fin.cases (motive := fun k : Fin 5 => value (Fin.ofNat 172 (k.val + 52)) j % 3943 = if (Fin.ofNat 172 (k.val + 52)) = j then 1 else 0) (row_52 j) (Fin.cases (motive := fun k : Fin 4 => value (Fin.ofNat 172 (k.val + 53)) j % 3943 = if (Fin.ofNat 172 (k.val + 53)) = j then 1 else 0) (row_53 j) (Fin.cases (motive := fun k : Fin 3 => value (Fin.ofNat 172 (k.val + 54)) j % 3943 = if (Fin.ofNat 172 (k.val + 54)) = j then 1 else 0) (row_54 j) (Fin.cases (motive := fun k : Fin 2 => value (Fin.ofNat 172 (k.val + 55)) j % 3943 = if (Fin.ofNat 172 (k.val + 55)) = j then 1 else 0) (row_55 j) (Fin.cases (motive := fun k : Fin 1 => value (Fin.ofNat 172 (k.val + 56)) j % 3943 = if (Fin.ofNat 172 (k.val + 56)) = j then 1 else 0) (row_56 j) (fun z : Fin 0 => Fin.elim0 z))))))))) i

end Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalProduct
