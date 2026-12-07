import Brent.Paper2.Residual.ActualAnchorNaturalMinorProduct

/-! Bounded kernel arithmetic for physical-minor product rows 33 through 40. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalProduct

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem row_33 : ∀ j : Fin 172,
    value 33 j % 3943 = if (33 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_34 : ∀ j : Fin 172,
    value 34 j % 3943 = if (34 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_35 : ∀ j : Fin 172,
    value 35 j % 3943 = if (35 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_36 : ∀ j : Fin 172,
    value 36 j % 3943 = if (36 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_37 : ∀ j : Fin 172,
    value 37 j % 3943 = if (37 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_38 : ∀ j : Fin 172,
    value 38 j % 3943 = if (38 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_39 : ∀ j : Fin 172,
    value 39 j % 3943 = if (39 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_40 : ∀ j : Fin 172,
    value 40 j % 3943 = if (40 : Fin 172) = j then 1 else 0 := by
  decide +kernel

theorem rows_33_40 (i : Fin 8) : ∀ j : Fin 172,
    value (Fin.ofNat 172 (i.val + 33)) j % 3943 =
      if (Fin.ofNat 172 (i.val + 33)) = j then 1 else 0 := by
  intro j
  exact (Fin.cases (motive := fun k : Fin 8 => value (Fin.ofNat 172 (k.val + 33)) j % 3943 = if (Fin.ofNat 172 (k.val + 33)) = j then 1 else 0) (row_33 j) (Fin.cases (motive := fun k : Fin 7 => value (Fin.ofNat 172 (k.val + 34)) j % 3943 = if (Fin.ofNat 172 (k.val + 34)) = j then 1 else 0) (row_34 j) (Fin.cases (motive := fun k : Fin 6 => value (Fin.ofNat 172 (k.val + 35)) j % 3943 = if (Fin.ofNat 172 (k.val + 35)) = j then 1 else 0) (row_35 j) (Fin.cases (motive := fun k : Fin 5 => value (Fin.ofNat 172 (k.val + 36)) j % 3943 = if (Fin.ofNat 172 (k.val + 36)) = j then 1 else 0) (row_36 j) (Fin.cases (motive := fun k : Fin 4 => value (Fin.ofNat 172 (k.val + 37)) j % 3943 = if (Fin.ofNat 172 (k.val + 37)) = j then 1 else 0) (row_37 j) (Fin.cases (motive := fun k : Fin 3 => value (Fin.ofNat 172 (k.val + 38)) j % 3943 = if (Fin.ofNat 172 (k.val + 38)) = j then 1 else 0) (row_38 j) (Fin.cases (motive := fun k : Fin 2 => value (Fin.ofNat 172 (k.val + 39)) j % 3943 = if (Fin.ofNat 172 (k.val + 39)) = j then 1 else 0) (row_39 j) (Fin.cases (motive := fun k : Fin 1 => value (Fin.ofNat 172 (k.val + 40)) j % 3943 = if (Fin.ofNat 172 (k.val + 40)) = j then 1 else 0) (row_40 j) (fun z : Fin 0 => Fin.elim0 z))))))))) i

end Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalProduct
