import Brent.Paper2.Residual.ActualAnchorNaturalMinorEntries

/-! Core residue certificates for original scalar-minor rows 105 through 112. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalMinor

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem row_105 : ∀ j : Fin 172,
    value 105 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 105 j.val % 3943 := by
  decide +kernel

private theorem row_106 : ∀ j : Fin 172,
    value 106 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 106 j.val % 3943 := by
  decide +kernel

private theorem row_107 : ∀ j : Fin 172,
    value 107 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 107 j.val % 3943 := by
  decide +kernel

private theorem row_108 : ∀ j : Fin 172,
    value 108 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 108 j.val % 3943 := by
  decide +kernel

private theorem row_109 : ∀ j : Fin 172,
    value 109 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 109 j.val % 3943 := by
  decide +kernel

private theorem row_110 : ∀ j : Fin 172,
    value 110 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 110 j.val % 3943 := by
  decide +kernel

private theorem row_111 : ∀ j : Fin 172,
    value 111 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 111 j.val % 3943 := by
  decide +kernel

private theorem row_112 : ∀ j : Fin 172,
    value 112 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 112 j.val % 3943 := by
  decide +kernel

theorem rows_105_112 (i : Fin 8) : ∀ j : Fin 172,
    value (Fin.ofNat 172 (i.val + 105)) j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (i.val + 105)).val j.val % 3943 := by
  intro j
  exact (Fin.cases (motive := fun k : Fin 8 => value (Fin.ofNat 172 (k.val + 105)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 105)).val j.val % 3943) (row_105 j) (Fin.cases (motive := fun k : Fin 7 => value (Fin.ofNat 172 (k.val + 106)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 106)).val j.val % 3943) (row_106 j) (Fin.cases (motive := fun k : Fin 6 => value (Fin.ofNat 172 (k.val + 107)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 107)).val j.val % 3943) (row_107 j) (Fin.cases (motive := fun k : Fin 5 => value (Fin.ofNat 172 (k.val + 108)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 108)).val j.val % 3943) (row_108 j) (Fin.cases (motive := fun k : Fin 4 => value (Fin.ofNat 172 (k.val + 109)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 109)).val j.val % 3943) (row_109 j) (Fin.cases (motive := fun k : Fin 3 => value (Fin.ofNat 172 (k.val + 110)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 110)).val j.val % 3943) (row_110 j) (Fin.cases (motive := fun k : Fin 2 => value (Fin.ofNat 172 (k.val + 111)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 111)).val j.val % 3943) (row_111 j) (Fin.cases (motive := fun k : Fin 1 => value (Fin.ofNat 172 (k.val + 112)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 112)).val j.val % 3943) (row_112 j) (fun z : Fin 0 => Fin.elim0 z))))))))) i

end Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalMinor
