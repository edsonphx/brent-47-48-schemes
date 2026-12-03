import Brent.Paper2.Residual.ActualAnchorNaturalMinorEntries

/-! Core residue certificates for original scalar-minor rows 65 through 72. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalMinor

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem row_65 : ∀ j : Fin 172,
    value 65 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 65 j.val % 3943 := by
  decide +kernel

private theorem row_66 : ∀ j : Fin 172,
    value 66 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 66 j.val % 3943 := by
  decide +kernel

private theorem row_67 : ∀ j : Fin 172,
    value 67 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 67 j.val % 3943 := by
  decide +kernel

private theorem row_68 : ∀ j : Fin 172,
    value 68 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 68 j.val % 3943 := by
  decide +kernel

private theorem row_69 : ∀ j : Fin 172,
    value 69 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 69 j.val % 3943 := by
  decide +kernel

private theorem row_70 : ∀ j : Fin 172,
    value 70 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 70 j.val % 3943 := by
  decide +kernel

private theorem row_71 : ∀ j : Fin 172,
    value 71 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 71 j.val % 3943 := by
  decide +kernel

private theorem row_72 : ∀ j : Fin 172,
    value 72 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 72 j.val % 3943 := by
  decide +kernel

theorem rows_65_72 (i : Fin 8) : ∀ j : Fin 172,
    value (Fin.ofNat 172 (i.val + 65)) j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (i.val + 65)).val j.val % 3943 := by
  intro j
  exact (Fin.cases (motive := fun k : Fin 8 => value (Fin.ofNat 172 (k.val + 65)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 65)).val j.val % 3943) (row_65 j) (Fin.cases (motive := fun k : Fin 7 => value (Fin.ofNat 172 (k.val + 66)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 66)).val j.val % 3943) (row_66 j) (Fin.cases (motive := fun k : Fin 6 => value (Fin.ofNat 172 (k.val + 67)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 67)).val j.val % 3943) (row_67 j) (Fin.cases (motive := fun k : Fin 5 => value (Fin.ofNat 172 (k.val + 68)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 68)).val j.val % 3943) (row_68 j) (Fin.cases (motive := fun k : Fin 4 => value (Fin.ofNat 172 (k.val + 69)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 69)).val j.val % 3943) (row_69 j) (Fin.cases (motive := fun k : Fin 3 => value (Fin.ofNat 172 (k.val + 70)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 70)).val j.val % 3943) (row_70 j) (Fin.cases (motive := fun k : Fin 2 => value (Fin.ofNat 172 (k.val + 71)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 71)).val j.val % 3943) (row_71 j) (Fin.cases (motive := fun k : Fin 1 => value (Fin.ofNat 172 (k.val + 72)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 72)).val j.val % 3943) (row_72 j) (fun z : Fin 0 => Fin.elim0 z))))))))) i

end Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalMinor
