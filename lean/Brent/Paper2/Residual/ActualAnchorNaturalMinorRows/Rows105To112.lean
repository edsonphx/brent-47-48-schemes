import Brent.Paper2.Residual.ActualAnchorNaturalMinorProduct

/-! Bounded kernel arithmetic for physical-minor product rows 105 through 112. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalProduct

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem row_105 : ∀ j : Fin 172,
    value 105 j % 3943 = if (105 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_106 : ∀ j : Fin 172,
    value 106 j % 3943 = if (106 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_107 : ∀ j : Fin 172,
    value 107 j % 3943 = if (107 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_108 : ∀ j : Fin 172,
    value 108 j % 3943 = if (108 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_109 : ∀ j : Fin 172,
    value 109 j % 3943 = if (109 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_110 : ∀ j : Fin 172,
    value 110 j % 3943 = if (110 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_111 : ∀ j : Fin 172,
    value 111 j % 3943 = if (111 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_112 : ∀ j : Fin 172,
    value 112 j % 3943 = if (112 : Fin 172) = j then 1 else 0 := by
  decide +kernel

theorem rows_105_112 (i : Fin 8) : ∀ j : Fin 172,
    value (Fin.ofNat 172 (i.val + 105)) j % 3943 =
      if (Fin.ofNat 172 (i.val + 105)) = j then 1 else 0 := by
  intro j
  exact (Fin.cases (motive := fun k : Fin 8 => value (Fin.ofNat 172 (k.val + 105)) j % 3943 = if (Fin.ofNat 172 (k.val + 105)) = j then 1 else 0) (row_105 j) (Fin.cases (motive := fun k : Fin 7 => value (Fin.ofNat 172 (k.val + 106)) j % 3943 = if (Fin.ofNat 172 (k.val + 106)) = j then 1 else 0) (row_106 j) (Fin.cases (motive := fun k : Fin 6 => value (Fin.ofNat 172 (k.val + 107)) j % 3943 = if (Fin.ofNat 172 (k.val + 107)) = j then 1 else 0) (row_107 j) (Fin.cases (motive := fun k : Fin 5 => value (Fin.ofNat 172 (k.val + 108)) j % 3943 = if (Fin.ofNat 172 (k.val + 108)) = j then 1 else 0) (row_108 j) (Fin.cases (motive := fun k : Fin 4 => value (Fin.ofNat 172 (k.val + 109)) j % 3943 = if (Fin.ofNat 172 (k.val + 109)) = j then 1 else 0) (row_109 j) (Fin.cases (motive := fun k : Fin 3 => value (Fin.ofNat 172 (k.val + 110)) j % 3943 = if (Fin.ofNat 172 (k.val + 110)) = j then 1 else 0) (row_110 j) (Fin.cases (motive := fun k : Fin 2 => value (Fin.ofNat 172 (k.val + 111)) j % 3943 = if (Fin.ofNat 172 (k.val + 111)) = j then 1 else 0) (row_111 j) (Fin.cases (motive := fun k : Fin 1 => value (Fin.ofNat 172 (k.val + 112)) j % 3943 = if (Fin.ofNat 172 (k.val + 112)) = j then 1 else 0) (row_112 j) (fun z : Fin 0 => Fin.elim0 z))))))))) i

end Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalProduct
