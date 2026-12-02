import Brent.Paper2.Residual.ActualAnchorNaturalMinorProduct

/-! Bounded kernel arithmetic for physical-minor product rows 17 through 24. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalProduct

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem row_17 : ∀ j : Fin 172,
    value 17 j % 3943 = if (17 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_18 : ∀ j : Fin 172,
    value 18 j % 3943 = if (18 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_19 : ∀ j : Fin 172,
    value 19 j % 3943 = if (19 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_20 : ∀ j : Fin 172,
    value 20 j % 3943 = if (20 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_21 : ∀ j : Fin 172,
    value 21 j % 3943 = if (21 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_22 : ∀ j : Fin 172,
    value 22 j % 3943 = if (22 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_23 : ∀ j : Fin 172,
    value 23 j % 3943 = if (23 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_24 : ∀ j : Fin 172,
    value 24 j % 3943 = if (24 : Fin 172) = j then 1 else 0 := by
  decide +kernel

theorem rows_17_24 (i : Fin 8) : ∀ j : Fin 172,
    value (Fin.ofNat 172 (i.val + 17)) j % 3943 =
      if (Fin.ofNat 172 (i.val + 17)) = j then 1 else 0 := by
  intro j
  exact (Fin.cases (motive := fun k : Fin 8 => value (Fin.ofNat 172 (k.val + 17)) j % 3943 = if (Fin.ofNat 172 (k.val + 17)) = j then 1 else 0) (row_17 j) (Fin.cases (motive := fun k : Fin 7 => value (Fin.ofNat 172 (k.val + 18)) j % 3943 = if (Fin.ofNat 172 (k.val + 18)) = j then 1 else 0) (row_18 j) (Fin.cases (motive := fun k : Fin 6 => value (Fin.ofNat 172 (k.val + 19)) j % 3943 = if (Fin.ofNat 172 (k.val + 19)) = j then 1 else 0) (row_19 j) (Fin.cases (motive := fun k : Fin 5 => value (Fin.ofNat 172 (k.val + 20)) j % 3943 = if (Fin.ofNat 172 (k.val + 20)) = j then 1 else 0) (row_20 j) (Fin.cases (motive := fun k : Fin 4 => value (Fin.ofNat 172 (k.val + 21)) j % 3943 = if (Fin.ofNat 172 (k.val + 21)) = j then 1 else 0) (row_21 j) (Fin.cases (motive := fun k : Fin 3 => value (Fin.ofNat 172 (k.val + 22)) j % 3943 = if (Fin.ofNat 172 (k.val + 22)) = j then 1 else 0) (row_22 j) (Fin.cases (motive := fun k : Fin 2 => value (Fin.ofNat 172 (k.val + 23)) j % 3943 = if (Fin.ofNat 172 (k.val + 23)) = j then 1 else 0) (row_23 j) (Fin.cases (motive := fun k : Fin 1 => value (Fin.ofNat 172 (k.val + 24)) j % 3943 = if (Fin.ofNat 172 (k.val + 24)) = j then 1 else 0) (row_24 j) (fun z : Fin 0 => Fin.elim0 z))))))))) i

end Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalProduct
