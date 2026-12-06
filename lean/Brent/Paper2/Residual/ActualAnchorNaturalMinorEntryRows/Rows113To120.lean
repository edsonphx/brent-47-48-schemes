import Brent.Paper2.Residual.ActualAnchorNaturalMinorEntries

/-! Core residue certificates for original scalar-minor rows 113 through 120. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalMinor

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem row_113 : ∀ j : Fin 172,
    value 113 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 113 j.val % 3943 := by
  decide +kernel

private theorem row_114 : ∀ j : Fin 172,
    value 114 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 114 j.val % 3943 := by
  decide +kernel

private theorem row_115 : ∀ j : Fin 172,
    value 115 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 115 j.val % 3943 := by
  decide +kernel

private theorem row_116 : ∀ j : Fin 172,
    value 116 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 116 j.val % 3943 := by
  decide +kernel

private theorem row_117 : ∀ j : Fin 172,
    value 117 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 117 j.val % 3943 := by
  decide +kernel

private theorem row_118 : ∀ j : Fin 172,
    value 118 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 118 j.val % 3943 := by
  decide +kernel

private theorem row_119 : ∀ j : Fin 172,
    value 119 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 119 j.val % 3943 := by
  decide +kernel

private theorem row_120 : ∀ j : Fin 172,
    value 120 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 120 j.val % 3943 := by
  decide +kernel

theorem rows_113_120 (i : Fin 8) : ∀ j : Fin 172,
    value (Fin.ofNat 172 (i.val + 113)) j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (i.val + 113)).val j.val % 3943 := by
  intro j
  exact (Fin.cases (motive := fun k : Fin 8 => value (Fin.ofNat 172 (k.val + 113)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 113)).val j.val % 3943) (row_113 j) (Fin.cases (motive := fun k : Fin 7 => value (Fin.ofNat 172 (k.val + 114)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 114)).val j.val % 3943) (row_114 j) (Fin.cases (motive := fun k : Fin 6 => value (Fin.ofNat 172 (k.val + 115)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 115)).val j.val % 3943) (row_115 j) (Fin.cases (motive := fun k : Fin 5 => value (Fin.ofNat 172 (k.val + 116)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 116)).val j.val % 3943) (row_116 j) (Fin.cases (motive := fun k : Fin 4 => value (Fin.ofNat 172 (k.val + 117)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 117)).val j.val % 3943) (row_117 j) (Fin.cases (motive := fun k : Fin 3 => value (Fin.ofNat 172 (k.val + 118)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 118)).val j.val % 3943) (row_118 j) (Fin.cases (motive := fun k : Fin 2 => value (Fin.ofNat 172 (k.val + 119)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 119)).val j.val % 3943) (row_119 j) (Fin.cases (motive := fun k : Fin 1 => value (Fin.ofNat 172 (k.val + 120)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 120)).val j.val % 3943) (row_120 j) (fun z : Fin 0 => Fin.elim0 z))))))))) i

end Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalMinor
