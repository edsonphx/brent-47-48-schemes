import Brent.Paper2.Residual.ActualAnchorNaturalMinorProduct

/-! Bounded kernel arithmetic for physical-minor product rows 89 through 96. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalProduct

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem row_89 : ∀ j : Fin 172,
    value 89 j % 3943 = if (89 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_90 : ∀ j : Fin 172,
    value 90 j % 3943 = if (90 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_91 : ∀ j : Fin 172,
    value 91 j % 3943 = if (91 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_92 : ∀ j : Fin 172,
    value 92 j % 3943 = if (92 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_93 : ∀ j : Fin 172,
    value 93 j % 3943 = if (93 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_94 : ∀ j : Fin 172,
    value 94 j % 3943 = if (94 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_95 : ∀ j : Fin 172,
    value 95 j % 3943 = if (95 : Fin 172) = j then 1 else 0 := by
  decide +kernel

private theorem row_96 : ∀ j : Fin 172,
    value 96 j % 3943 = if (96 : Fin 172) = j then 1 else 0 := by
  decide +kernel

theorem rows_89_96 (i : Fin 8) : ∀ j : Fin 172,
    value (Fin.ofNat 172 (i.val + 89)) j % 3943 =
      if (Fin.ofNat 172 (i.val + 89)) = j then 1 else 0 := by
  intro j
  exact (Fin.cases (motive := fun k : Fin 8 => value (Fin.ofNat 172 (k.val + 89)) j % 3943 = if (Fin.ofNat 172 (k.val + 89)) = j then 1 else 0) (row_89 j) (Fin.cases (motive := fun k : Fin 7 => value (Fin.ofNat 172 (k.val + 90)) j % 3943 = if (Fin.ofNat 172 (k.val + 90)) = j then 1 else 0) (row_90 j) (Fin.cases (motive := fun k : Fin 6 => value (Fin.ofNat 172 (k.val + 91)) j % 3943 = if (Fin.ofNat 172 (k.val + 91)) = j then 1 else 0) (row_91 j) (Fin.cases (motive := fun k : Fin 5 => value (Fin.ofNat 172 (k.val + 92)) j % 3943 = if (Fin.ofNat 172 (k.val + 92)) = j then 1 else 0) (row_92 j) (Fin.cases (motive := fun k : Fin 4 => value (Fin.ofNat 172 (k.val + 93)) j % 3943 = if (Fin.ofNat 172 (k.val + 93)) = j then 1 else 0) (row_93 j) (Fin.cases (motive := fun k : Fin 3 => value (Fin.ofNat 172 (k.val + 94)) j % 3943 = if (Fin.ofNat 172 (k.val + 94)) = j then 1 else 0) (row_94 j) (Fin.cases (motive := fun k : Fin 2 => value (Fin.ofNat 172 (k.val + 95)) j % 3943 = if (Fin.ofNat 172 (k.val + 95)) = j then 1 else 0) (row_95 j) (Fin.cases (motive := fun k : Fin 1 => value (Fin.ofNat 172 (k.val + 96)) j % 3943 = if (Fin.ofNat 172 (k.val + 96)) = j then 1 else 0) (row_96 j) (fun z : Fin 0 => Fin.elim0 z))))))))) i

end Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalProduct
