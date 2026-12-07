import Brent.Paper2.Residual.ActualAnchorNaturalMinorEntries

/-! Core residue certificates for original scalar-minor rows 81 through 88. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalMinor

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem row_81 : ∀ j : Fin 172,
    value 81 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 81 j.val % 3943 := by
  decide +kernel

private theorem row_82 : ∀ j : Fin 172,
    value 82 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 82 j.val % 3943 := by
  decide +kernel

private theorem row_83 : ∀ j : Fin 172,
    value 83 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 83 j.val % 3943 := by
  decide +kernel

private theorem row_84 : ∀ j : Fin 172,
    value 84 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 84 j.val % 3943 := by
  decide +kernel

private theorem row_85 : ∀ j : Fin 172,
    value 85 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 85 j.val % 3943 := by
  decide +kernel

private theorem row_86 : ∀ j : Fin 172,
    value 86 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 86 j.val % 3943 := by
  decide +kernel

private theorem row_87 : ∀ j : Fin 172,
    value 87 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 87 j.val % 3943 := by
  decide +kernel

private theorem row_88 : ∀ j : Fin 172,
    value 88 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 88 j.val % 3943 := by
  decide +kernel

theorem rows_81_88 (i : Fin 8) : ∀ j : Fin 172,
    value (Fin.ofNat 172 (i.val + 81)) j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (i.val + 81)).val j.val % 3943 := by
  intro j
  exact (Fin.cases (motive := fun k : Fin 8 => value (Fin.ofNat 172 (k.val + 81)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 81)).val j.val % 3943) (row_81 j) (Fin.cases (motive := fun k : Fin 7 => value (Fin.ofNat 172 (k.val + 82)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 82)).val j.val % 3943) (row_82 j) (Fin.cases (motive := fun k : Fin 6 => value (Fin.ofNat 172 (k.val + 83)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 83)).val j.val % 3943) (row_83 j) (Fin.cases (motive := fun k : Fin 5 => value (Fin.ofNat 172 (k.val + 84)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 84)).val j.val % 3943) (row_84 j) (Fin.cases (motive := fun k : Fin 4 => value (Fin.ofNat 172 (k.val + 85)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 85)).val j.val % 3943) (row_85 j) (Fin.cases (motive := fun k : Fin 3 => value (Fin.ofNat 172 (k.val + 86)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 86)).val j.val % 3943) (row_86 j) (Fin.cases (motive := fun k : Fin 2 => value (Fin.ofNat 172 (k.val + 87)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 87)).val j.val % 3943) (row_87 j) (Fin.cases (motive := fun k : Fin 1 => value (Fin.ofNat 172 (k.val + 88)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 88)).val j.val % 3943) (row_88 j) (fun z : Fin 0 => Fin.elim0 z))))))))) i

end Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalMinor
