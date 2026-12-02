import Brent.Paper2.Residual.ActualAnchorNaturalMinorEntries

/-! Core residue certificates for original scalar-minor rows 1 through 8. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalMinor

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem row_1 : ∀ j : Fin 172,
    value 1 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 1 j.val % 3943 := by
  decide +kernel

private theorem row_2 : ∀ j : Fin 172,
    value 2 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 2 j.val % 3943 := by
  decide +kernel

private theorem row_3 : ∀ j : Fin 172,
    value 3 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 3 j.val % 3943 := by
  decide +kernel

private theorem row_4 : ∀ j : Fin 172,
    value 4 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 4 j.val % 3943 := by
  decide +kernel

private theorem row_5 : ∀ j : Fin 172,
    value 5 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 5 j.val % 3943 := by
  decide +kernel

private theorem row_6 : ∀ j : Fin 172,
    value 6 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 6 j.val % 3943 := by
  decide +kernel

private theorem row_7 : ∀ j : Fin 172,
    value 7 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 7 j.val % 3943 := by
  decide +kernel

private theorem row_8 : ∀ j : Fin 172,
    value 8 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 8 j.val % 3943 := by
  decide +kernel

theorem rows_1_8 (i : Fin 8) : ∀ j : Fin 172,
    value (Fin.ofNat 172 (i.val + 1)) j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (i.val + 1)).val j.val % 3943 := by
  intro j
  exact (Fin.cases (motive := fun k : Fin 8 => value (Fin.ofNat 172 (k.val + 1)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 1)).val j.val % 3943) (row_1 j) (Fin.cases (motive := fun k : Fin 7 => value (Fin.ofNat 172 (k.val + 2)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 2)).val j.val % 3943) (row_2 j) (Fin.cases (motive := fun k : Fin 6 => value (Fin.ofNat 172 (k.val + 3)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 3)).val j.val % 3943) (row_3 j) (Fin.cases (motive := fun k : Fin 5 => value (Fin.ofNat 172 (k.val + 4)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 4)).val j.val % 3943) (row_4 j) (Fin.cases (motive := fun k : Fin 4 => value (Fin.ofNat 172 (k.val + 5)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 5)).val j.val % 3943) (row_5 j) (Fin.cases (motive := fun k : Fin 3 => value (Fin.ofNat 172 (k.val + 6)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 6)).val j.val % 3943) (row_6 j) (Fin.cases (motive := fun k : Fin 2 => value (Fin.ofNat 172 (k.val + 7)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 7)).val j.val % 3943) (row_7 j) (Fin.cases (motive := fun k : Fin 1 => value (Fin.ofNat 172 (k.val + 8)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 8)).val j.val % 3943) (row_8 j) (fun z : Fin 0 => Fin.elim0 z))))))))) i

end Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalMinor
