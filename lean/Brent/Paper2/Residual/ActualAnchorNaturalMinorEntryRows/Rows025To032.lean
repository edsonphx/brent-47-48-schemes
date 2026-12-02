import Brent.Paper2.Residual.ActualAnchorNaturalMinorEntries

/-! Core residue certificates for original scalar-minor rows 25 through 32. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalMinor

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem row_25 : ∀ j : Fin 172,
    value 25 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 25 j.val % 3943 := by
  decide +kernel

private theorem row_26 : ∀ j : Fin 172,
    value 26 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 26 j.val % 3943 := by
  decide +kernel

private theorem row_27 : ∀ j : Fin 172,
    value 27 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 27 j.val % 3943 := by
  decide +kernel

private theorem row_28 : ∀ j : Fin 172,
    value 28 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 28 j.val % 3943 := by
  decide +kernel

private theorem row_29 : ∀ j : Fin 172,
    value 29 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 29 j.val % 3943 := by
  decide +kernel

private theorem row_30 : ∀ j : Fin 172,
    value 30 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 30 j.val % 3943 := by
  decide +kernel

private theorem row_31 : ∀ j : Fin 172,
    value 31 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 31 j.val % 3943 := by
  decide +kernel

private theorem row_32 : ∀ j : Fin 172,
    value 32 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 32 j.val % 3943 := by
  decide +kernel

theorem rows_25_32 (i : Fin 8) : ∀ j : Fin 172,
    value (Fin.ofNat 172 (i.val + 25)) j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (i.val + 25)).val j.val % 3943 := by
  intro j
  exact (Fin.cases (motive := fun k : Fin 8 => value (Fin.ofNat 172 (k.val + 25)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 25)).val j.val % 3943) (row_25 j) (Fin.cases (motive := fun k : Fin 7 => value (Fin.ofNat 172 (k.val + 26)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 26)).val j.val % 3943) (row_26 j) (Fin.cases (motive := fun k : Fin 6 => value (Fin.ofNat 172 (k.val + 27)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 27)).val j.val % 3943) (row_27 j) (Fin.cases (motive := fun k : Fin 5 => value (Fin.ofNat 172 (k.val + 28)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 28)).val j.val % 3943) (row_28 j) (Fin.cases (motive := fun k : Fin 4 => value (Fin.ofNat 172 (k.val + 29)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 29)).val j.val % 3943) (row_29 j) (Fin.cases (motive := fun k : Fin 3 => value (Fin.ofNat 172 (k.val + 30)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 30)).val j.val % 3943) (row_30 j) (Fin.cases (motive := fun k : Fin 2 => value (Fin.ofNat 172 (k.val + 31)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 31)).val j.val % 3943) (row_31 j) (Fin.cases (motive := fun k : Fin 1 => value (Fin.ofNat 172 (k.val + 32)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 32)).val j.val % 3943) (row_32 j) (fun z : Fin 0 => Fin.elim0 z))))))))) i

end Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalMinor
