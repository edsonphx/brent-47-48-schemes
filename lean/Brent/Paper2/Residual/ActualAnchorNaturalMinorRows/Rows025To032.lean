import Brent.Paper2.Residual.ActualAnchorNaturalMinorProduct

/-! Bounded kernel arithmetic for physical-minor product rows 25 through 32. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalProduct

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem row_25 : ∀ j : Fin 172,
    value 25 j % 3943 = if (25 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_26 : ∀ j : Fin 172,
    value 26 j % 3943 = if (26 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_27 : ∀ j : Fin 172,
    value 27 j % 3943 = if (27 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_28 : ∀ j : Fin 172,
    value 28 j % 3943 = if (28 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_29 : ∀ j : Fin 172,
    value 29 j % 3943 = if (29 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_30 : ∀ j : Fin 172,
    value 30 j % 3943 = if (30 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_31 : ∀ j : Fin 172,
    value 31 j % 3943 = if (31 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_32 : ∀ j : Fin 172,
    value 32 j % 3943 = if (32 : Fin 172) = j then 1 else 0 := by
  decide +kernel

theorem rows_25_32 (i : Fin 8) : ∀ j : Fin 172,
    value (Fin.ofNat 172 (i.val + 25)) j % 3943 =
      if (Fin.ofNat 172 (i.val + 25)) = j then 1 else 0 := by
  intro j
  exact (Fin.cases (motive := fun k : Fin 8 => value (Fin.ofNat 172 (k.val + 25)) j % 3943 = if (Fin.ofNat 172 (k.val + 25)) = j then 1 else 0) (row_25 j) (Fin.cases (motive := fun k : Fin 7 => value (Fin.ofNat 172 (k.val + 26)) j % 3943 = if (Fin.ofNat 172 (k.val + 26)) = j then 1 else 0) (row_26 j) (Fin.cases (motive := fun k : Fin 6 => value (Fin.ofNat 172 (k.val + 27)) j % 3943 = if (Fin.ofNat 172 (k.val + 27)) = j then 1 else 0) (row_27 j) (Fin.cases (motive := fun k : Fin 5 => value (Fin.ofNat 172 (k.val + 28)) j % 3943 = if (Fin.ofNat 172 (k.val + 28)) = j then 1 else 0) (row_28 j) (Fin.cases (motive := fun k : Fin 4 => value (Fin.ofNat 172 (k.val + 29)) j % 3943 = if (Fin.ofNat 172 (k.val + 29)) = j then 1 else 0) (row_29 j) (Fin.cases (motive := fun k : Fin 3 => value (Fin.ofNat 172 (k.val + 30)) j % 3943 = if (Fin.ofNat 172 (k.val + 30)) = j then 1 else 0) (row_30 j) (Fin.cases (motive := fun k : Fin 2 => value (Fin.ofNat 172 (k.val + 31)) j % 3943 = if (Fin.ofNat 172 (k.val + 31)) = j then 1 else 0) (row_31 j) (Fin.cases (motive := fun k : Fin 1 => value (Fin.ofNat 172 (k.val + 32)) j % 3943 = if (Fin.ofNat 172 (k.val + 32)) = j then 1 else 0) (row_32 j) (fun z : Fin 0 => Fin.elim0 z))))))))) i

end Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalProduct
