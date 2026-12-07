import Brent.Paper2.Residual.ActualAnchorNaturalMinorEntries

/-! Core residue certificates for original scalar-minor rows 145 through 152. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalMinor

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem row_145 : ∀ j : Fin 172,
    value 145 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 145 j.val % 3943 := by
  decide +kernel

private theorem row_146 : ∀ j : Fin 172,
    value 146 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 146 j.val % 3943 := by
  decide +kernel

private theorem row_147 : ∀ j : Fin 172,
    value 147 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 147 j.val % 3943 := by
  decide +kernel

private theorem row_148 : ∀ j : Fin 172,
    value 148 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 148 j.val % 3943 := by
  decide +kernel

private theorem row_149 : ∀ j : Fin 172,
    value 149 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 149 j.val % 3943 := by
  decide +kernel

private theorem row_150 : ∀ j : Fin 172,
    value 150 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 150 j.val % 3943 := by
  decide +kernel

private theorem row_151 : ∀ j : Fin 172,
    value 151 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 151 j.val % 3943 := by
  decide +kernel

private theorem row_152 : ∀ j : Fin 172,
    value 152 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 152 j.val % 3943 := by
  decide +kernel

theorem rows_145_152 (i : Fin 8) : ∀ j : Fin 172,
    value (Fin.ofNat 172 (i.val + 145)) j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (i.val + 145)).val j.val % 3943 := by
  intro j
  exact (Fin.cases (motive := fun k : Fin 8 => value (Fin.ofNat 172 (k.val + 145)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 145)).val j.val % 3943) (row_145 j) (Fin.cases (motive := fun k : Fin 7 => value (Fin.ofNat 172 (k.val + 146)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 146)).val j.val % 3943) (row_146 j) (Fin.cases (motive := fun k : Fin 6 => value (Fin.ofNat 172 (k.val + 147)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 147)).val j.val % 3943) (row_147 j) (Fin.cases (motive := fun k : Fin 5 => value (Fin.ofNat 172 (k.val + 148)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 148)).val j.val % 3943) (row_148 j) (Fin.cases (motive := fun k : Fin 4 => value (Fin.ofNat 172 (k.val + 149)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 149)).val j.val % 3943) (row_149 j) (Fin.cases (motive := fun k : Fin 3 => value (Fin.ofNat 172 (k.val + 150)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 150)).val j.val % 3943) (row_150 j) (Fin.cases (motive := fun k : Fin 2 => value (Fin.ofNat 172 (k.val + 151)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 151)).val j.val % 3943) (row_151 j) (Fin.cases (motive := fun k : Fin 1 => value (Fin.ofNat 172 (k.val + 152)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 152)).val j.val % 3943) (row_152 j) (fun z : Fin 0 => Fin.elim0 z))))))))) i

end Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalMinor
