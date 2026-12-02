import Brent.Paper2.Residual.ActualAnchorNaturalMinorEntries

/-! Core residue certificates for original scalar-minor rows 41 through 48. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalMinor

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem row_41 : ∀ j : Fin 172,
    value 41 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 41 j.val % 3943 := by
  decide +kernel

private theorem row_42 : ∀ j : Fin 172,
    value 42 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 42 j.val % 3943 := by
  decide +kernel

private theorem row_43 : ∀ j : Fin 172,
    value 43 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 43 j.val % 3943 := by
  decide +kernel

private theorem row_44 : ∀ j : Fin 172,
    value 44 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 44 j.val % 3943 := by
  decide +kernel

private theorem row_45 : ∀ j : Fin 172,
    value 45 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 45 j.val % 3943 := by
  decide +kernel

private theorem row_46 : ∀ j : Fin 172,
    value 46 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 46 j.val % 3943 := by
  decide +kernel

private theorem row_47 : ∀ j : Fin 172,
    value 47 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 47 j.val % 3943 := by
  decide +kernel

private theorem row_48 : ∀ j : Fin 172,
    value 48 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 48 j.val % 3943 := by
  decide +kernel

theorem rows_41_48 (i : Fin 8) : ∀ j : Fin 172,
    value (Fin.ofNat 172 (i.val + 41)) j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (i.val + 41)).val j.val % 3943 := by
  intro j
  exact (Fin.cases (motive := fun k : Fin 8 => value (Fin.ofNat 172 (k.val + 41)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 41)).val j.val % 3943) (row_41 j) (Fin.cases (motive := fun k : Fin 7 => value (Fin.ofNat 172 (k.val + 42)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 42)).val j.val % 3943) (row_42 j) (Fin.cases (motive := fun k : Fin 6 => value (Fin.ofNat 172 (k.val + 43)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 43)).val j.val % 3943) (row_43 j) (Fin.cases (motive := fun k : Fin 5 => value (Fin.ofNat 172 (k.val + 44)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 44)).val j.val % 3943) (row_44 j) (Fin.cases (motive := fun k : Fin 4 => value (Fin.ofNat 172 (k.val + 45)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 45)).val j.val % 3943) (row_45 j) (Fin.cases (motive := fun k : Fin 3 => value (Fin.ofNat 172 (k.val + 46)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 46)).val j.val % 3943) (row_46 j) (Fin.cases (motive := fun k : Fin 2 => value (Fin.ofNat 172 (k.val + 47)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 47)).val j.val % 3943) (row_47 j) (Fin.cases (motive := fun k : Fin 1 => value (Fin.ofNat 172 (k.val + 48)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 48)).val j.val % 3943) (row_48 j) (fun z : Fin 0 => Fin.elim0 z))))))))) i

end Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalMinor
