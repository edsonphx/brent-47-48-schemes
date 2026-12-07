import Brent.Paper2.Residual.ActualAnchorPhysicalWitness
import Brent.Paper2.Residual.ActualAnchorNaturalMinorProduct

/-! Exact compatibility of witness columns and inverse rows 104 through 111.
Closed checks select each named array once before enumerating its entries. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.PackedCompatibility

open Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem minor_104 : ∀ i : Fin 172,
    minorCol104.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 104 := by
  decide +kernel

private theorem inverse_104 : ∀ j : Fin 172,
    leftRow104.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 104 j.val := by
  decide +kernel

private theorem minor_105 : ∀ i : Fin 172,
    minorCol105.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 105 := by
  decide +kernel

private theorem inverse_105 : ∀ j : Fin 172,
    leftRow105.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 105 j.val := by
  decide +kernel

private theorem minor_106 : ∀ i : Fin 172,
    minorCol106.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 106 := by
  decide +kernel

private theorem inverse_106 : ∀ j : Fin 172,
    leftRow106.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 106 j.val := by
  decide +kernel

private theorem minor_107 : ∀ i : Fin 172,
    minorCol107.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 107 := by
  decide +kernel

private theorem inverse_107 : ∀ j : Fin 172,
    leftRow107.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 107 j.val := by
  decide +kernel

private theorem minor_108 : ∀ i : Fin 172,
    minorCol108.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 108 := by
  decide +kernel

private theorem inverse_108 : ∀ j : Fin 172,
    leftRow108.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 108 j.val := by
  decide +kernel

private theorem minor_109 : ∀ i : Fin 172,
    minorCol109.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 109 := by
  decide +kernel

private theorem inverse_109 : ∀ j : Fin 172,
    leftRow109.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 109 j.val := by
  decide +kernel

private theorem minor_110 : ∀ i : Fin 172,
    minorCol110.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 110 := by
  decide +kernel

private theorem inverse_110 : ∀ j : Fin 172,
    leftRow110.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 110 j.val := by
  decide +kernel

private theorem minor_111 : ∀ i : Fin 172,
    minorCol111.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 111 := by
  decide +kernel

private theorem inverse_111 : ∀ j : Fin 172,
    leftRow111.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 111 j.val := by
  decide +kernel

theorem minor_columns_104_111 (index : Fin 8) : ∀ i : Fin 172,
    (minorCols.getD (index.val + 104) #[]).getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (index.val + 104) := by
  intro i
  exact (Fin.cases (motive := fun k : Fin 8 => (minorCols.getD (k.val + 104) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 104)) (minor_104 i) (Fin.cases (motive := fun k : Fin 7 => (minorCols.getD (k.val + 105) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 105)) (minor_105 i) (Fin.cases (motive := fun k : Fin 6 => (minorCols.getD (k.val + 106) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 106)) (minor_106 i) (Fin.cases (motive := fun k : Fin 5 => (minorCols.getD (k.val + 107) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 107)) (minor_107 i) (Fin.cases (motive := fun k : Fin 4 => (minorCols.getD (k.val + 108) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 108)) (minor_108 i) (Fin.cases (motive := fun k : Fin 3 => (minorCols.getD (k.val + 109) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 109)) (minor_109 i) (Fin.cases (motive := fun k : Fin 2 => (minorCols.getD (k.val + 110) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 110)) (minor_110 i) (Fin.cases (motive := fun k : Fin 1 => (minorCols.getD (k.val + 111) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 111)) (minor_111 i) (fun z : Fin 0 => Fin.elim0 z))))))))) index

theorem inverse_rows_104_111 (index : Fin 8) : ∀ j : Fin 172,
    (leftRows.getD (index.val + 104) #[]).getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows (index.val + 104) j.val := by
  intro j
  exact (Fin.cases (motive := fun k : Fin 8 => (leftRows.getD (k.val + 104) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 104) j.val) (inverse_104 j) (Fin.cases (motive := fun k : Fin 7 => (leftRows.getD (k.val + 105) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 105) j.val) (inverse_105 j) (Fin.cases (motive := fun k : Fin 6 => (leftRows.getD (k.val + 106) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 106) j.val) (inverse_106 j) (Fin.cases (motive := fun k : Fin 5 => (leftRows.getD (k.val + 107) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 107) j.val) (inverse_107 j) (Fin.cases (motive := fun k : Fin 4 => (leftRows.getD (k.val + 108) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 108) j.val) (inverse_108 j) (Fin.cases (motive := fun k : Fin 3 => (leftRows.getD (k.val + 109) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 109) j.val) (inverse_109 j) (Fin.cases (motive := fun k : Fin 2 => (leftRows.getD (k.val + 110) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 110) j.val) (inverse_110 j) (Fin.cases (motive := fun k : Fin 1 => (leftRows.getD (k.val + 111) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 111) j.val) (inverse_111 j) (fun z : Fin 0 => Fin.elim0 z))))))))) index

end Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.PackedCompatibility
