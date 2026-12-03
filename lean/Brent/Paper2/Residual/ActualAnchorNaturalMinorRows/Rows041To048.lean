import Brent.Paper2.Residual.ActualAnchorNaturalMinorProduct

/-! Bounded kernel arithmetic for physical-minor product rows 41 through 48. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalProduct

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem row_41 : ∀ j : Fin 172,
    value 41 j % 3943 = if (41 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_42 : ∀ j : Fin 172,
    value 42 j % 3943 = if (42 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_43 : ∀ j : Fin 172,
    value 43 j % 3943 = if (43 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_44 : ∀ j : Fin 172,
    value 44 j % 3943 = if (44 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_45 : ∀ j : Fin 172,
    value 45 j % 3943 = if (45 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_46 : ∀ j : Fin 172,
    value 46 j % 3943 = if (46 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_47 : ∀ j : Fin 172,
    value 47 j % 3943 = if (47 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_48 : ∀ j : Fin 172,
    value 48 j % 3943 = if (48 : Fin 172) = j then 1 else 0 := by
  decide +kernel

theorem rows_41_48 (i : Fin 8) : ∀ j : Fin 172,
    value (Fin.ofNat 172 (i.val + 41)) j % 3943 =
      if (Fin.ofNat 172 (i.val + 41)) = j then 1 else 0 := by
  intro j
  exact (Fin.cases (motive := fun k : Fin 8 => value (Fin.ofNat 172 (k.val + 41)) j % 3943 = if (Fin.ofNat 172 (k.val + 41)) = j then 1 else 0) (row_41 j) (Fin.cases (motive := fun k : Fin 7 => value (Fin.ofNat 172 (k.val + 42)) j % 3943 = if (Fin.ofNat 172 (k.val + 42)) = j then 1 else 0) (row_42 j) (Fin.cases (motive := fun k : Fin 6 => value (Fin.ofNat 172 (k.val + 43)) j % 3943 = if (Fin.ofNat 172 (k.val + 43)) = j then 1 else 0) (row_43 j) (Fin.cases (motive := fun k : Fin 5 => value (Fin.ofNat 172 (k.val + 44)) j % 3943 = if (Fin.ofNat 172 (k.val + 44)) = j then 1 else 0) (row_44 j) (Fin.cases (motive := fun k : Fin 4 => value (Fin.ofNat 172 (k.val + 45)) j % 3943 = if (Fin.ofNat 172 (k.val + 45)) = j then 1 else 0) (row_45 j) (Fin.cases (motive := fun k : Fin 3 => value (Fin.ofNat 172 (k.val + 46)) j % 3943 = if (Fin.ofNat 172 (k.val + 46)) = j then 1 else 0) (row_46 j) (Fin.cases (motive := fun k : Fin 2 => value (Fin.ofNat 172 (k.val + 47)) j % 3943 = if (Fin.ofNat 172 (k.val + 47)) = j then 1 else 0) (row_47 j) (Fin.cases (motive := fun k : Fin 1 => value (Fin.ofNat 172 (k.val + 48)) j % 3943 = if (Fin.ofNat 172 (k.val + 48)) = j then 1 else 0) (row_48 j) (fun z : Fin 0 => Fin.elim0 z))))))))) i

end Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalProduct
