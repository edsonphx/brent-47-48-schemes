import Brent.Paper2.Residual.ActualAnchorPhysicalWitness
import Brent.Paper2.Residual.ActualAnchorNaturalMinorProduct

/-! Exact compatibility of witness columns and inverse rows 88 through 95.
Closed checks select each named array once before enumerating its entries. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.PackedCompatibility

open Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem minor_88 : ∀ i : Fin 172,
    minorCol88.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 88 := by
  decide +kernel

private theorem inverse_88 : ∀ j : Fin 172,
    leftRow88.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 88 j.val := by
  decide +kernel

private theorem minor_89 : ∀ i : Fin 172,
    minorCol89.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 89 := by
  decide +kernel

private theorem inverse_89 : ∀ j : Fin 172,
    leftRow89.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 89 j.val := by
  decide +kernel

private theorem minor_90 : ∀ i : Fin 172,
    minorCol90.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 90 := by
  decide +kernel

private theorem inverse_90 : ∀ j : Fin 172,
    leftRow90.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 90 j.val := by
  decide +kernel

private theorem minor_91 : ∀ i : Fin 172,
    minorCol91.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 91 := by
  decide +kernel

private theorem inverse_91 : ∀ j : Fin 172,
    leftRow91.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 91 j.val := by
  decide +kernel

private theorem minor_92 : ∀ i : Fin 172,
    minorCol92.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 92 := by
  decide +kernel

private theorem inverse_92 : ∀ j : Fin 172,
    leftRow92.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 92 j.val := by
  decide +kernel

private theorem minor_93 : ∀ i : Fin 172,
    minorCol93.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 93 := by
  decide +kernel

private theorem inverse_93 : ∀ j : Fin 172,
    leftRow93.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 93 j.val := by
  decide +kernel

private theorem minor_94 : ∀ i : Fin 172,
    minorCol94.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 94 := by
  decide +kernel

private theorem inverse_94 : ∀ j : Fin 172,
    leftRow94.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 94 j.val := by
  decide +kernel

private theorem minor_95 : ∀ i : Fin 172,
    minorCol95.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 95 := by
  decide +kernel

private theorem inverse_95 : ∀ j : Fin 172,
    leftRow95.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 95 j.val := by
  decide +kernel

theorem minor_columns_88_95 (index : Fin 8) : ∀ i : Fin 172,
    (minorCols.getD (index.val + 88) #[]).getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (index.val + 88) := by
  intro i
  exact (Fin.cases (motive := fun k : Fin 8 => (minorCols.getD (k.val + 88) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 88)) (minor_88 i) (Fin.cases (motive := fun k : Fin 7 => (minorCols.getD (k.val + 89) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 89)) (minor_89 i) (Fin.cases (motive := fun k : Fin 6 => (minorCols.getD (k.val + 90) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 90)) (minor_90 i) (Fin.cases (motive := fun k : Fin 5 => (minorCols.getD (k.val + 91) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 91)) (minor_91 i) (Fin.cases (motive := fun k : Fin 4 => (minorCols.getD (k.val + 92) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 92)) (minor_92 i) (Fin.cases (motive := fun k : Fin 3 => (minorCols.getD (k.val + 93) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 93)) (minor_93 i) (Fin.cases (motive := fun k : Fin 2 => (minorCols.getD (k.val + 94) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 94)) (minor_94 i) (Fin.cases (motive := fun k : Fin 1 => (minorCols.getD (k.val + 95) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 95)) (minor_95 i) (fun z : Fin 0 => Fin.elim0 z))))))))) index

theorem inverse_rows_88_95 (index : Fin 8) : ∀ j : Fin 172,
    (leftRows.getD (index.val + 88) #[]).getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows (index.val + 88) j.val := by
  intro j
  exact (Fin.cases (motive := fun k : Fin 8 => (leftRows.getD (k.val + 88) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 88) j.val) (inverse_88 j) (Fin.cases (motive := fun k : Fin 7 => (leftRows.getD (k.val + 89) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 89) j.val) (inverse_89 j) (Fin.cases (motive := fun k : Fin 6 => (leftRows.getD (k.val + 90) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 90) j.val) (inverse_90 j) (Fin.cases (motive := fun k : Fin 5 => (leftRows.getD (k.val + 91) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 91) j.val) (inverse_91 j) (Fin.cases (motive := fun k : Fin 4 => (leftRows.getD (k.val + 92) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 92) j.val) (inverse_92 j) (Fin.cases (motive := fun k : Fin 3 => (leftRows.getD (k.val + 93) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 93) j.val) (inverse_93 j) (Fin.cases (motive := fun k : Fin 2 => (leftRows.getD (k.val + 94) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 94) j.val) (inverse_94 j) (Fin.cases (motive := fun k : Fin 1 => (leftRows.getD (k.val + 95) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 95) j.val) (inverse_95 j) (fun z : Fin 0 => Fin.elim0 z))))))))) index

end Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.PackedCompatibility
