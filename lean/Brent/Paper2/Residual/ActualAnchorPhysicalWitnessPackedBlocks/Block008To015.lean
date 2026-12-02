import Brent.Paper2.Residual.ActualAnchorPhysicalWitness
import Brent.Paper2.Residual.ActualAnchorNaturalMinorProduct

/-! Exact compatibility of witness columns and inverse rows 8 through 15.
Closed checks select each named array once before enumerating its entries. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.PackedCompatibility

open Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem minor_8 : ∀ i : Fin 172,
    minorCol8.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 8 := by
  decide +kernel

private theorem inverse_8 : ∀ j : Fin 172,
    leftRow8.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 8 j.val := by
  decide +kernel

private theorem minor_9 : ∀ i : Fin 172,
    minorCol9.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 9 := by
  decide +kernel

private theorem inverse_9 : ∀ j : Fin 172,
    leftRow9.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 9 j.val := by
  decide +kernel

private theorem minor_10 : ∀ i : Fin 172,
    minorCol10.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 10 := by
  decide +kernel

private theorem inverse_10 : ∀ j : Fin 172,
    leftRow10.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 10 j.val := by
  decide +kernel

private theorem minor_11 : ∀ i : Fin 172,
    minorCol11.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 11 := by
  decide +kernel

private theorem inverse_11 : ∀ j : Fin 172,
    leftRow11.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 11 j.val := by
  decide +kernel

private theorem minor_12 : ∀ i : Fin 172,
    minorCol12.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 12 := by
  decide +kernel

private theorem inverse_12 : ∀ j : Fin 172,
    leftRow12.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 12 j.val := by
  decide +kernel

private theorem minor_13 : ∀ i : Fin 172,
    minorCol13.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 13 := by
  decide +kernel

private theorem inverse_13 : ∀ j : Fin 172,
    leftRow13.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 13 j.val := by
  decide +kernel

private theorem minor_14 : ∀ i : Fin 172,
    minorCol14.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 14 := by
  decide +kernel

private theorem inverse_14 : ∀ j : Fin 172,
    leftRow14.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 14 j.val := by
  decide +kernel

private theorem minor_15 : ∀ i : Fin 172,
    minorCol15.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 15 := by
  decide +kernel

private theorem inverse_15 : ∀ j : Fin 172,
    leftRow15.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 15 j.val := by
  decide +kernel

theorem minor_columns_8_15 (index : Fin 8) : ∀ i : Fin 172,
    (minorCols.getD (index.val + 8) #[]).getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (index.val + 8) := by
  intro i
  exact (Fin.cases (motive := fun k : Fin 8 => (minorCols.getD (k.val + 8) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 8)) (minor_8 i) (Fin.cases (motive := fun k : Fin 7 => (minorCols.getD (k.val + 9) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 9)) (minor_9 i) (Fin.cases (motive := fun k : Fin 6 => (minorCols.getD (k.val + 10) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 10)) (minor_10 i) (Fin.cases (motive := fun k : Fin 5 => (minorCols.getD (k.val + 11) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 11)) (minor_11 i) (Fin.cases (motive := fun k : Fin 4 => (minorCols.getD (k.val + 12) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 12)) (minor_12 i) (Fin.cases (motive := fun k : Fin 3 => (minorCols.getD (k.val + 13) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 13)) (minor_13 i) (Fin.cases (motive := fun k : Fin 2 => (minorCols.getD (k.val + 14) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 14)) (minor_14 i) (Fin.cases (motive := fun k : Fin 1 => (minorCols.getD (k.val + 15) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 15)) (minor_15 i) (fun z : Fin 0 => Fin.elim0 z))))))))) index

theorem inverse_rows_8_15 (index : Fin 8) : ∀ j : Fin 172,
    (leftRows.getD (index.val + 8) #[]).getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows (index.val + 8) j.val := by
  intro j
  exact (Fin.cases (motive := fun k : Fin 8 => (leftRows.getD (k.val + 8) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 8) j.val) (inverse_8 j) (Fin.cases (motive := fun k : Fin 7 => (leftRows.getD (k.val + 9) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 9) j.val) (inverse_9 j) (Fin.cases (motive := fun k : Fin 6 => (leftRows.getD (k.val + 10) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 10) j.val) (inverse_10 j) (Fin.cases (motive := fun k : Fin 5 => (leftRows.getD (k.val + 11) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 11) j.val) (inverse_11 j) (Fin.cases (motive := fun k : Fin 4 => (leftRows.getD (k.val + 12) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 12) j.val) (inverse_12 j) (Fin.cases (motive := fun k : Fin 3 => (leftRows.getD (k.val + 13) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 13) j.val) (inverse_13 j) (Fin.cases (motive := fun k : Fin 2 => (leftRows.getD (k.val + 14) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 14) j.val) (inverse_14 j) (Fin.cases (motive := fun k : Fin 1 => (leftRows.getD (k.val + 15) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 15) j.val) (inverse_15 j) (fun z : Fin 0 => Fin.elim0 z))))))))) index

end Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.PackedCompatibility
