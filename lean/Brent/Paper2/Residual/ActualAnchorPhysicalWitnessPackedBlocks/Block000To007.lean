import Brent.Paper2.Residual.ActualAnchorPhysicalWitness
import Brent.Paper2.Residual.ActualAnchorNaturalMinorProduct

/-! Exact compatibility of witness columns and inverse rows 0 through 7.
Closed checks select each named array once before enumerating its entries. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.PackedCompatibility

open Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem minor_0 : ∀ i : Fin 172,
    minorCol0.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 0 := by
  decide +kernel

private theorem inverse_0 : ∀ j : Fin 172,
    leftRow0.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 0 j.val := by
  decide +kernel

private theorem minor_1 : ∀ i : Fin 172,
    minorCol1.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 1 := by
  decide +kernel

private theorem inverse_1 : ∀ j : Fin 172,
    leftRow1.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 1 j.val := by
  decide +kernel

private theorem minor_2 : ∀ i : Fin 172,
    minorCol2.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 2 := by
  decide +kernel

private theorem inverse_2 : ∀ j : Fin 172,
    leftRow2.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 2 j.val := by
  decide +kernel

private theorem minor_3 : ∀ i : Fin 172,
    minorCol3.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 3 := by
  decide +kernel

private theorem inverse_3 : ∀ j : Fin 172,
    leftRow3.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 3 j.val := by
  decide +kernel

private theorem minor_4 : ∀ i : Fin 172,
    minorCol4.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 4 := by
  decide +kernel

private theorem inverse_4 : ∀ j : Fin 172,
    leftRow4.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 4 j.val := by
  decide +kernel

private theorem minor_5 : ∀ i : Fin 172,
    minorCol5.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 5 := by
  decide +kernel

private theorem inverse_5 : ∀ j : Fin 172,
    leftRow5.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 5 j.val := by
  decide +kernel

private theorem minor_6 : ∀ i : Fin 172,
    minorCol6.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 6 := by
  decide +kernel

private theorem inverse_6 : ∀ j : Fin 172,
    leftRow6.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 6 j.val := by
  decide +kernel

private theorem minor_7 : ∀ i : Fin 172,
    minorCol7.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 7 := by
  decide +kernel

private theorem inverse_7 : ∀ j : Fin 172,
    leftRow7.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 7 j.val := by
  decide +kernel

theorem minor_columns_0_7 (index : Fin 8) : ∀ i : Fin 172,
    (minorCols.getD (index.val + 0) #[]).getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (index.val + 0) := by
  intro i
  exact (Fin.cases (motive := fun k : Fin 8 => (minorCols.getD (k.val + 0) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 0)) (minor_0 i) (Fin.cases (motive := fun k : Fin 7 => (minorCols.getD (k.val + 1) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 1)) (minor_1 i) (Fin.cases (motive := fun k : Fin 6 => (minorCols.getD (k.val + 2) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 2)) (minor_2 i) (Fin.cases (motive := fun k : Fin 5 => (minorCols.getD (k.val + 3) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 3)) (minor_3 i) (Fin.cases (motive := fun k : Fin 4 => (minorCols.getD (k.val + 4) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 4)) (minor_4 i) (Fin.cases (motive := fun k : Fin 3 => (minorCols.getD (k.val + 5) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 5)) (minor_5 i) (Fin.cases (motive := fun k : Fin 2 => (minorCols.getD (k.val + 6) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 6)) (minor_6 i) (Fin.cases (motive := fun k : Fin 1 => (minorCols.getD (k.val + 7) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 7)) (minor_7 i) (fun z : Fin 0 => Fin.elim0 z))))))))) index

theorem inverse_rows_0_7 (index : Fin 8) : ∀ j : Fin 172,
    (leftRows.getD (index.val + 0) #[]).getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows (index.val + 0) j.val := by
  intro j
  exact (Fin.cases (motive := fun k : Fin 8 => (leftRows.getD (k.val + 0) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 0) j.val) (inverse_0 j) (Fin.cases (motive := fun k : Fin 7 => (leftRows.getD (k.val + 1) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 1) j.val) (inverse_1 j) (Fin.cases (motive := fun k : Fin 6 => (leftRows.getD (k.val + 2) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 2) j.val) (inverse_2 j) (Fin.cases (motive := fun k : Fin 5 => (leftRows.getD (k.val + 3) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 3) j.val) (inverse_3 j) (Fin.cases (motive := fun k : Fin 4 => (leftRows.getD (k.val + 4) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 4) j.val) (inverse_4 j) (Fin.cases (motive := fun k : Fin 3 => (leftRows.getD (k.val + 5) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 5) j.val) (inverse_5 j) (Fin.cases (motive := fun k : Fin 2 => (leftRows.getD (k.val + 6) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 6) j.val) (inverse_6 j) (Fin.cases (motive := fun k : Fin 1 => (leftRows.getD (k.val + 7) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 7) j.val) (inverse_7 j) (fun z : Fin 0 => Fin.elim0 z))))))))) index

end Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.PackedCompatibility
