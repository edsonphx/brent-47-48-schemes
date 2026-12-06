import Brent.Paper2.Residual.ActualAnchorNaturalMinorEntries

/-! Core residue certificates for original scalar-minor rows 97 through 104. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalMinor

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem row_97 : ∀ j : Fin 172,
    value 97 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 97 j.val % 3943 := by
  decide +kernel

private theorem row_98 : ∀ j : Fin 172,
    value 98 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 98 j.val % 3943 := by
  decide +kernel

private theorem row_99 : ∀ j : Fin 172,
    value 99 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 99 j.val % 3943 := by
  decide +kernel

private theorem row_100 : ∀ j : Fin 172,
    value 100 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 100 j.val % 3943 := by
  decide +kernel

private theorem row_101 : ∀ j : Fin 172,
    value 101 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 101 j.val % 3943 := by
  decide +kernel

private theorem row_102 : ∀ j : Fin 172,
    value 102 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 102 j.val % 3943 := by
  decide +kernel

private theorem row_103 : ∀ j : Fin 172,
    value 103 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 103 j.val % 3943 := by
  decide +kernel

private theorem row_104 : ∀ j : Fin 172,
    value 104 j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows 104 j.val % 3943 := by
  decide +kernel

theorem rows_97_104 (i : Fin 8) : ∀ j : Fin 172,
    value (Fin.ofNat 172 (i.val + 97)) j % 3943 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (i.val + 97)).val j.val % 3943 := by
  intro j
  exact (Fin.cases (motive := fun k : Fin 8 => value (Fin.ofNat 172 (k.val + 97)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 97)).val j.val % 3943) (row_97 j) (Fin.cases (motive := fun k : Fin 7 => value (Fin.ofNat 172 (k.val + 98)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 98)).val j.val % 3943) (row_98 j) (Fin.cases (motive := fun k : Fin 6 => value (Fin.ofNat 172 (k.val + 99)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 99)).val j.val % 3943) (row_99 j) (Fin.cases (motive := fun k : Fin 5 => value (Fin.ofNat 172 (k.val + 100)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 100)).val j.val % 3943) (row_100 j) (Fin.cases (motive := fun k : Fin 4 => value (Fin.ofNat 172 (k.val + 101)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 101)).val j.val % 3943) (row_101 j) (Fin.cases (motive := fun k : Fin 3 => value (Fin.ofNat 172 (k.val + 102)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 102)).val j.val % 3943) (row_102 j) (Fin.cases (motive := fun k : Fin 2 => value (Fin.ofNat 172 (k.val + 103)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 103)).val j.val % 3943) (row_103 j) (Fin.cases (motive := fun k : Fin 1 => value (Fin.ofNat 172 (k.val + 104)) j % 3943 = NaturalProduct.naturalEntry NaturalProduct.minorRows (Fin.ofNat 172 (k.val + 104)).val j.val % 3943) (row_104 j) (fun z : Fin 0 => Fin.elim0 z))))))))) i

end Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalMinor
