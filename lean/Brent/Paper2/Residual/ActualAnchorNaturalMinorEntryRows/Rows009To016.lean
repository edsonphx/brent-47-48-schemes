import Brent.Paper2.Residual.ActualAnchorNaturalMinorEntries

/-! Core residue certificates for original scalar-minor rows 9 through 16. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalMinor

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem row_9 : ∀ j : Fin 172,
    value 9 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 9 j.val % 3943 := by
  decide +kernel

private theorem row_10 : ∀ j : Fin 172,
    value 10 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 10 j.val % 3943 := by
  decide +kernel

private theorem row_11 : ∀ j : Fin 172,
    value 11 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 11 j.val % 3943 := by
  decide +kernel

private theorem row_12 : ∀ j : Fin 172,
    value 12 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 12 j.val % 3943 := by
  decide +kernel

private theorem row_13 : ∀ j : Fin 172,
    value 13 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 13 j.val % 3943 := by
  decide +kernel

private theorem row_14 : ∀ j : Fin 172,
    value 14 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 14 j.val % 3943 := by
  decide +kernel

private theorem row_15 : ∀ j : Fin 172,
    value 15 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 15 j.val % 3943 := by
  decide +kernel

private theorem row_16 : ∀ j : Fin 172,
    value 16 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 16 j.val % 3943 := by
  decide +kernel

theorem rows_9_16 (i : Fin 8) : ∀ j : Fin 172,
    value (Fin.ofNat 172 (i.val + 9)) j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (i.val + 9)).val j.val % 3943 := by
  intro j
  exact (Fin.cases (motive := fun k : Fin 8 => value (Fin.ofNat 172 (k.val + 9)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 9)).val j.val % 3943) (row_9 j) (Fin.cases (motive := fun k : Fin 7 => value (Fin.ofNat 172 (k.val + 10)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 10)).val j.val % 3943) (row_10 j) (Fin.cases (motive := fun k : Fin 6 => value (Fin.ofNat 172 (k.val + 11)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 11)).val j.val % 3943) (row_11 j) (Fin.cases (motive := fun k : Fin 5 => value (Fin.ofNat 172 (k.val + 12)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 12)).val j.val % 3943) (row_12 j) (Fin.cases (motive := fun k : Fin 4 => value (Fin.ofNat 172 (k.val + 13)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 13)).val j.val % 3943) (row_13 j) (Fin.cases (motive := fun k : Fin 3 => value (Fin.ofNat 172 (k.val + 14)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 14)).val j.val % 3943) (row_14 j) (Fin.cases (motive := fun k : Fin 2 => value (Fin.ofNat 172 (k.val + 15)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 15)).val j.val % 3943) (row_15 j) (Fin.cases (motive := fun k : Fin 1 => value (Fin.ofNat 172 (k.val + 16)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 16)).val j.val % 3943) (row_16 j) (fun z : Fin 0 => Fin.elim0 z))))))))) i

end Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalMinor
