import Brent.Paper2.Residual.ActualAnchorNaturalMinorEntries

/-! Core residue certificates for original scalar-minor rows 129 through 136. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalMinor

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem row_129 : ∀ j : Fin 172,
    value 129 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 129 j.val % 3943 := by
  decide +kernel

private theorem row_130 : ∀ j : Fin 172,
    value 130 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 130 j.val % 3943 := by
  decide +kernel

private theorem row_131 : ∀ j : Fin 172,
    value 131 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 131 j.val % 3943 := by
  decide +kernel

private theorem row_132 : ∀ j : Fin 172,
    value 132 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 132 j.val % 3943 := by
  decide +kernel

private theorem row_133 : ∀ j : Fin 172,
    value 133 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 133 j.val % 3943 := by
  decide +kernel

private theorem row_134 : ∀ j : Fin 172,
    value 134 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 134 j.val % 3943 := by
  decide +kernel

private theorem row_135 : ∀ j : Fin 172,
    value 135 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 135 j.val % 3943 := by
  decide +kernel

private theorem row_136 : ∀ j : Fin 172,
    value 136 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 136 j.val % 3943 := by
  decide +kernel

theorem rows_129_136 (i : Fin 8) : ∀ j : Fin 172,
    value (Fin.ofNat 172 (i.val + 129)) j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (i.val + 129)).val j.val % 3943 := by
  intro j
  exact (Fin.cases (motive := fun k : Fin 8 => value (Fin.ofNat 172 (k.val + 129)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 129)).val j.val % 3943) (row_129 j) (Fin.cases (motive := fun k : Fin 7 => value (Fin.ofNat 172 (k.val + 130)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 130)).val j.val % 3943) (row_130 j) (Fin.cases (motive := fun k : Fin 6 => value (Fin.ofNat 172 (k.val + 131)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 131)).val j.val % 3943) (row_131 j) (Fin.cases (motive := fun k : Fin 5 => value (Fin.ofNat 172 (k.val + 132)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 132)).val j.val % 3943) (row_132 j) (Fin.cases (motive := fun k : Fin 4 => value (Fin.ofNat 172 (k.val + 133)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 133)).val j.val % 3943) (row_133 j) (Fin.cases (motive := fun k : Fin 3 => value (Fin.ofNat 172 (k.val + 134)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 134)).val j.val % 3943) (row_134 j) (Fin.cases (motive := fun k : Fin 2 => value (Fin.ofNat 172 (k.val + 135)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 135)).val j.val % 3943) (row_135 j) (Fin.cases (motive := fun k : Fin 1 => value (Fin.ofNat 172 (k.val + 136)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 136)).val j.val % 3943) (row_136 j) (fun z : Fin 0 => Fin.elim0 z))))))))) i

end Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalMinor
