import Brent.Paper2.Residual.ActualAnchorPhysicalWitness
import Brent.Paper2.Residual.ActualAnchorNaturalMinorProduct

/-! Exact compatibility of witness columns and inverse rows 136 through 143.
Closed checks select each named array once before enumerating its entries. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.PackedCompatibility

open Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem minor_136 : ∀ i : Fin 172,
    minorCol136.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 136 := by
  decide +kernel

private theorem inverse_136 : ∀ j : Fin 172,
    leftRow136.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 136 j.val := by
  decide +kernel

private theorem minor_137 : ∀ i : Fin 172,
    minorCol137.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 137 := by
  decide +kernel

private theorem inverse_137 : ∀ j : Fin 172,
    leftRow137.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 137 j.val := by
  decide +kernel

private theorem minor_138 : ∀ i : Fin 172,
    minorCol138.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 138 := by
  decide +kernel

private theorem inverse_138 : ∀ j : Fin 172,
    leftRow138.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 138 j.val := by
  decide +kernel

private theorem minor_139 : ∀ i : Fin 172,
    minorCol139.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 139 := by
  decide +kernel

private theorem inverse_139 : ∀ j : Fin 172,
    leftRow139.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 139 j.val := by
  decide +kernel

private theorem minor_140 : ∀ i : Fin 172,
    minorCol140.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 140 := by
  decide +kernel

private theorem inverse_140 : ∀ j : Fin 172,
    leftRow140.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 140 j.val := by
  decide +kernel

private theorem minor_141 : ∀ i : Fin 172,
    minorCol141.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 141 := by
  decide +kernel

private theorem inverse_141 : ∀ j : Fin 172,
    leftRow141.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 141 j.val := by
  decide +kernel

private theorem minor_142 : ∀ i : Fin 172,
    minorCol142.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 142 := by
  decide +kernel

private theorem inverse_142 : ∀ j : Fin 172,
    leftRow142.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 142 j.val := by
  decide +kernel

private theorem minor_143 : ∀ i : Fin 172,
    minorCol143.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 143 := by
  decide +kernel

private theorem inverse_143 : ∀ j : Fin 172,
    leftRow143.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 143 j.val := by
  decide +kernel

theorem minor_columns_136_143 (index : Fin 8) : ∀ i : Fin 172,
    (minorCols.getD (index.val + 136) #[]).getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (index.val + 136) := by
  intro i
  exact (Fin.cases (motive := fun k : Fin 8 => (minorCols.getD (k.val + 136) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 136)) (minor_136 i) (Fin.cases (motive := fun k : Fin 7 => (minorCols.getD (k.val + 137) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 137)) (minor_137 i) (Fin.cases (motive := fun k : Fin 6 => (minorCols.getD (k.val + 138) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 138)) (minor_138 i) (Fin.cases (motive := fun k : Fin 5 => (minorCols.getD (k.val + 139) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 139)) (minor_139 i) (Fin.cases (motive := fun k : Fin 4 => (minorCols.getD (k.val + 140) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 140)) (minor_140 i) (Fin.cases (motive := fun k : Fin 3 => (minorCols.getD (k.val + 141) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 141)) (minor_141 i) (Fin.cases (motive := fun k : Fin 2 => (minorCols.getD (k.val + 142) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 142)) (minor_142 i) (Fin.cases (motive := fun k : Fin 1 => (minorCols.getD (k.val + 143) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 143)) (minor_143 i) (fun z : Fin 0 => Fin.elim0 z))))))))) index

theorem inverse_rows_136_143 (index : Fin 8) : ∀ j : Fin 172,
    (leftRows.getD (index.val + 136) #[]).getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows (index.val + 136) j.val := by
  intro j
  exact (Fin.cases (motive := fun k : Fin 8 => (leftRows.getD (k.val + 136) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 136) j.val) (inverse_136 j) (Fin.cases (motive := fun k : Fin 7 => (leftRows.getD (k.val + 137) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 137) j.val) (inverse_137 j) (Fin.cases (motive := fun k : Fin 6 => (leftRows.getD (k.val + 138) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 138) j.val) (inverse_138 j) (Fin.cases (motive := fun k : Fin 5 => (leftRows.getD (k.val + 139) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 139) j.val) (inverse_139 j) (Fin.cases (motive := fun k : Fin 4 => (leftRows.getD (k.val + 140) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 140) j.val) (inverse_140 j) (Fin.cases (motive := fun k : Fin 3 => (leftRows.getD (k.val + 141) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 141) j.val) (inverse_141 j) (Fin.cases (motive := fun k : Fin 2 => (leftRows.getD (k.val + 142) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 142) j.val) (inverse_142 j) (Fin.cases (motive := fun k : Fin 1 => (leftRows.getD (k.val + 143) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 143) j.val) (inverse_143 j) (fun z : Fin 0 => Fin.elim0 z))))))))) index

end Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.PackedCompatibility
