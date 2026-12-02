import Brent.Paper2.Residual.ActualAnchorNaturalMinorEntries

/-! Core residue certificates for original scalar-minor rows 153 through 160. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalMinor

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem row_153 : ∀ j : Fin 172,
    value 153 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 153 j.val % 3943 := by
  decide +kernel

private theorem row_154 : ∀ j : Fin 172,
    value 154 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 154 j.val % 3943 := by
  decide +kernel

private theorem row_155 : ∀ j : Fin 172,
    value 155 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 155 j.val % 3943 := by
  decide +kernel

private theorem row_156 : ∀ j : Fin 172,
    value 156 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 156 j.val % 3943 := by
  decide +kernel

private theorem row_157 : ∀ j : Fin 172,
    value 157 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 157 j.val % 3943 := by
  decide +kernel

private theorem row_158 : ∀ j : Fin 172,
    value 158 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 158 j.val % 3943 := by
  decide +kernel

private theorem row_159 : ∀ j : Fin 172,
    value 159 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 159 j.val % 3943 := by
  decide +kernel

private theorem row_160 : ∀ j : Fin 172,
    value 160 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 160 j.val % 3943 := by
  decide +kernel

theorem rows_153_160 (i : Fin 8) : ∀ j : Fin 172,
    value (Fin.ofNat 172 (i.val + 153)) j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (i.val + 153)).val j.val % 3943 := by
  intro j
  exact (Fin.cases (motive := fun k : Fin 8 => value (Fin.ofNat 172 (k.val + 153)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 153)).val j.val % 3943) (row_153 j) (Fin.cases (motive := fun k : Fin 7 => value (Fin.ofNat 172 (k.val + 154)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 154)).val j.val % 3943) (row_154 j) (Fin.cases (motive := fun k : Fin 6 => value (Fin.ofNat 172 (k.val + 155)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 155)).val j.val % 3943) (row_155 j) (Fin.cases (motive := fun k : Fin 5 => value (Fin.ofNat 172 (k.val + 156)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 156)).val j.val % 3943) (row_156 j) (Fin.cases (motive := fun k : Fin 4 => value (Fin.ofNat 172 (k.val + 157)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 157)).val j.val % 3943) (row_157 j) (Fin.cases (motive := fun k : Fin 3 => value (Fin.ofNat 172 (k.val + 158)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 158)).val j.val % 3943) (row_158 j) (Fin.cases (motive := fun k : Fin 2 => value (Fin.ofNat 172 (k.val + 159)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 159)).val j.val % 3943) (row_159 j) (Fin.cases (motive := fun k : Fin 1 => value (Fin.ofNat 172 (k.val + 160)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 160)).val j.val % 3943) (row_160 j) (fun z : Fin 0 => Fin.elim0 z))))))))) i

end Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalMinor
