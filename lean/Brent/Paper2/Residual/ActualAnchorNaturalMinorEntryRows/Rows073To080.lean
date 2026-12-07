import Brent.Paper2.Residual.ActualAnchorNaturalMinorEntries

/-! Core residue certificates for original scalar-minor rows 73 through 80. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalMinor

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem row_73 : ∀ j : Fin 172,
    value 73 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 73 j.val % 3943 := by
  decide +kernel

private theorem row_74 : ∀ j : Fin 172,
    value 74 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 74 j.val % 3943 := by
  decide +kernel

private theorem row_75 : ∀ j : Fin 172,
    value 75 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 75 j.val % 3943 := by
  decide +kernel

private theorem row_76 : ∀ j : Fin 172,
    value 76 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 76 j.val % 3943 := by
  decide +kernel

private theorem row_77 : ∀ j : Fin 172,
    value 77 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 77 j.val % 3943 := by
  decide +kernel

private theorem row_78 : ∀ j : Fin 172,
    value 78 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 78 j.val % 3943 := by
  decide +kernel

private theorem row_79 : ∀ j : Fin 172,
    value 79 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 79 j.val % 3943 := by
  decide +kernel

private theorem row_80 : ∀ j : Fin 172,
    value 80 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 80 j.val % 3943 := by
  decide +kernel

theorem rows_73_80 (i : Fin 8) : ∀ j : Fin 172,
    value (Fin.ofNat 172 (i.val + 73)) j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (i.val + 73)).val j.val % 3943 := by
  intro j
  exact (Fin.cases (motive := fun k : Fin 8 => value (Fin.ofNat 172 (k.val + 73)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 73)).val j.val % 3943) (row_73 j) (Fin.cases (motive := fun k : Fin 7 => value (Fin.ofNat 172 (k.val + 74)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 74)).val j.val % 3943) (row_74 j) (Fin.cases (motive := fun k : Fin 6 => value (Fin.ofNat 172 (k.val + 75)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 75)).val j.val % 3943) (row_75 j) (Fin.cases (motive := fun k : Fin 5 => value (Fin.ofNat 172 (k.val + 76)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 76)).val j.val % 3943) (row_76 j) (Fin.cases (motive := fun k : Fin 4 => value (Fin.ofNat 172 (k.val + 77)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 77)).val j.val % 3943) (row_77 j) (Fin.cases (motive := fun k : Fin 3 => value (Fin.ofNat 172 (k.val + 78)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 78)).val j.val % 3943) (row_78 j) (Fin.cases (motive := fun k : Fin 2 => value (Fin.ofNat 172 (k.val + 79)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 79)).val j.val % 3943) (row_79 j) (Fin.cases (motive := fun k : Fin 1 => value (Fin.ofNat 172 (k.val + 80)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 80)).val j.val % 3943) (row_80 j) (fun z : Fin 0 => Fin.elim0 z))))))))) i

end Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalMinor
