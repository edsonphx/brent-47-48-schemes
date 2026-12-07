import Brent.Paper2.Residual.ActualAnchorNaturalMinorProduct

/-! Bounded kernel arithmetic for physical-minor product rows 97 through 104. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalProduct

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem row_97 : ∀ j : Fin 172,
    value 97 j % 3943 = if (97 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_98 : ∀ j : Fin 172,
    value 98 j % 3943 = if (98 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_99 : ∀ j : Fin 172,
    value 99 j % 3943 = if (99 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_100 : ∀ j : Fin 172,
    value 100 j % 3943 = if (100 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_101 : ∀ j : Fin 172,
    value 101 j % 3943 = if (101 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_102 : ∀ j : Fin 172,
    value 102 j % 3943 = if (102 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_103 : ∀ j : Fin 172,
    value 103 j % 3943 = if (103 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_104 : ∀ j : Fin 172,
    value 104 j % 3943 = if (104 : Fin 172) = j then 1 else 0 := by
  decide +kernel

theorem rows_97_104 (i : Fin 8) : ∀ j : Fin 172,
    value (Fin.ofNat 172 (i.val + 97)) j % 3943 =
      if (Fin.ofNat 172 (i.val + 97)) = j then 1 else 0 := by
  intro j
  exact (Fin.cases (motive := fun k : Fin 8 => value (Fin.ofNat 172 (k.val + 97)) j % 3943 = if (Fin.ofNat 172 (k.val + 97)) = j then 1 else 0) (row_97 j) (Fin.cases (motive := fun k : Fin 7 => value (Fin.ofNat 172 (k.val + 98)) j % 3943 = if (Fin.ofNat 172 (k.val + 98)) = j then 1 else 0) (row_98 j) (Fin.cases (motive := fun k : Fin 6 => value (Fin.ofNat 172 (k.val + 99)) j % 3943 = if (Fin.ofNat 172 (k.val + 99)) = j then 1 else 0) (row_99 j) (Fin.cases (motive := fun k : Fin 5 => value (Fin.ofNat 172 (k.val + 100)) j % 3943 = if (Fin.ofNat 172 (k.val + 100)) = j then 1 else 0) (row_100 j) (Fin.cases (motive := fun k : Fin 4 => value (Fin.ofNat 172 (k.val + 101)) j % 3943 = if (Fin.ofNat 172 (k.val + 101)) = j then 1 else 0) (row_101 j) (Fin.cases (motive := fun k : Fin 3 => value (Fin.ofNat 172 (k.val + 102)) j % 3943 = if (Fin.ofNat 172 (k.val + 102)) = j then 1 else 0) (row_102 j) (Fin.cases (motive := fun k : Fin 2 => value (Fin.ofNat 172 (k.val + 103)) j % 3943 = if (Fin.ofNat 172 (k.val + 103)) = j then 1 else 0) (row_103 j) (Fin.cases (motive := fun k : Fin 1 => value (Fin.ofNat 172 (k.val + 104)) j % 3943 = if (Fin.ofNat 172 (k.val + 104)) = j then 1 else 0) (row_104 j) (fun z : Fin 0 => Fin.elim0 z))))))))) i

end Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalProduct
