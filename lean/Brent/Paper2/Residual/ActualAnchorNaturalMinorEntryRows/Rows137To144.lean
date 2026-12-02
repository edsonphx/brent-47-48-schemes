import Brent.Paper2.Residual.ActualAnchorNaturalMinorEntries

/-! Core residue certificates for original scalar-minor rows 137 through 144. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalMinor

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem row_137 : ∀ j : Fin 172,
    value 137 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 137 j.val % 3943 := by
  decide +kernel

private theorem row_138 : ∀ j : Fin 172,
    value 138 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 138 j.val % 3943 := by
  decide +kernel

private theorem row_139 : ∀ j : Fin 172,
    value 139 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 139 j.val % 3943 := by
  decide +kernel

private theorem row_140 : ∀ j : Fin 172,
    value 140 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 140 j.val % 3943 := by
  decide +kernel

private theorem row_141 : ∀ j : Fin 172,
    value 141 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 141 j.val % 3943 := by
  decide +kernel

private theorem row_142 : ∀ j : Fin 172,
    value 142 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 142 j.val % 3943 := by
  decide +kernel

private theorem row_143 : ∀ j : Fin 172,
    value 143 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 143 j.val % 3943 := by
  decide +kernel

private theorem row_144 : ∀ j : Fin 172,
    value 144 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 144 j.val % 3943 := by
  decide +kernel

theorem rows_137_144 (i : Fin 8) : ∀ j : Fin 172,
    value (Fin.ofNat 172 (i.val + 137)) j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (i.val + 137)).val j.val % 3943 := by
  intro j
  exact (Fin.cases (motive := fun k : Fin 8 => value (Fin.ofNat 172 (k.val + 137)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 137)).val j.val % 3943) (row_137 j) (Fin.cases (motive := fun k : Fin 7 => value (Fin.ofNat 172 (k.val + 138)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 138)).val j.val % 3943) (row_138 j) (Fin.cases (motive := fun k : Fin 6 => value (Fin.ofNat 172 (k.val + 139)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 139)).val j.val % 3943) (row_139 j) (Fin.cases (motive := fun k : Fin 5 => value (Fin.ofNat 172 (k.val + 140)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 140)).val j.val % 3943) (row_140 j) (Fin.cases (motive := fun k : Fin 4 => value (Fin.ofNat 172 (k.val + 141)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 141)).val j.val % 3943) (row_141 j) (Fin.cases (motive := fun k : Fin 3 => value (Fin.ofNat 172 (k.val + 142)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 142)).val j.val % 3943) (row_142 j) (Fin.cases (motive := fun k : Fin 2 => value (Fin.ofNat 172 (k.val + 143)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 143)).val j.val % 3943) (row_143 j) (Fin.cases (motive := fun k : Fin 1 => value (Fin.ofNat 172 (k.val + 144)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 144)).val j.val % 3943) (row_144 j) (fun z : Fin 0 => Fin.elim0 z))))))))) i

end Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalMinor
