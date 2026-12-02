import Brent.Paper2.Residual.ActualAnchorPhysicalWitness
import Brent.Paper2.Residual.ActualAnchorNaturalMinorProduct

/-! Exact compatibility of witness columns and inverse rows 48 through 55.
Closed checks select each named array once before enumerating its entries. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.PackedCompatibility

open Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem minor_48 : ∀ i : Fin 172,
    minorCol48.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 48 := by
  decide +kernel

private theorem inverse_48 : ∀ j : Fin 172,
    leftRow48.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 48 j.val := by
  decide +kernel

private theorem minor_49 : ∀ i : Fin 172,
    minorCol49.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 49 := by
  decide +kernel

private theorem inverse_49 : ∀ j : Fin 172,
    leftRow49.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 49 j.val := by
  decide +kernel

private theorem minor_50 : ∀ i : Fin 172,
    minorCol50.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 50 := by
  decide +kernel

private theorem inverse_50 : ∀ j : Fin 172,
    leftRow50.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 50 j.val := by
  decide +kernel

private theorem minor_51 : ∀ i : Fin 172,
    minorCol51.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 51 := by
  decide +kernel

private theorem inverse_51 : ∀ j : Fin 172,
    leftRow51.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 51 j.val := by
  decide +kernel

private theorem minor_52 : ∀ i : Fin 172,
    minorCol52.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 52 := by
  decide +kernel

private theorem inverse_52 : ∀ j : Fin 172,
    leftRow52.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 52 j.val := by
  decide +kernel

private theorem minor_53 : ∀ i : Fin 172,
    minorCol53.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 53 := by
  decide +kernel

private theorem inverse_53 : ∀ j : Fin 172,
    leftRow53.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 53 j.val := by
  decide +kernel

private theorem minor_54 : ∀ i : Fin 172,
    minorCol54.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 54 := by
  decide +kernel

private theorem inverse_54 : ∀ j : Fin 172,
    leftRow54.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 54 j.val := by
  decide +kernel

private theorem minor_55 : ∀ i : Fin 172,
    minorCol55.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 55 := by
  decide +kernel

private theorem inverse_55 : ∀ j : Fin 172,
    leftRow55.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 55 j.val := by
  decide +kernel

theorem minor_columns_48_55 (index : Fin 8) : ∀ i : Fin 172,
    (minorCols.getD (index.val + 48) #[]).getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (index.val + 48) := by
  intro i
  exact (Fin.cases (motive := fun k : Fin 8 => (minorCols.getD (k.val + 48) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 48)) (minor_48 i) (Fin.cases (motive := fun k : Fin 7 => (minorCols.getD (k.val + 49) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 49)) (minor_49 i) (Fin.cases (motive := fun k : Fin 6 => (minorCols.getD (k.val + 50) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 50)) (minor_50 i) (Fin.cases (motive := fun k : Fin 5 => (minorCols.getD (k.val + 51) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 51)) (minor_51 i) (Fin.cases (motive := fun k : Fin 4 => (minorCols.getD (k.val + 52) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 52)) (minor_52 i) (Fin.cases (motive := fun k : Fin 3 => (minorCols.getD (k.val + 53) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 53)) (minor_53 i) (Fin.cases (motive := fun k : Fin 2 => (minorCols.getD (k.val + 54) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 54)) (minor_54 i) (Fin.cases (motive := fun k : Fin 1 => (minorCols.getD (k.val + 55) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 55)) (minor_55 i) (fun z : Fin 0 => Fin.elim0 z))))))))) index

theorem inverse_rows_48_55 (index : Fin 8) : ∀ j : Fin 172,
    (leftRows.getD (index.val + 48) #[]).getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows (index.val + 48) j.val := by
  intro j
  exact (Fin.cases (motive := fun k : Fin 8 => (leftRows.getD (k.val + 48) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 48) j.val) (inverse_48 j) (Fin.cases (motive := fun k : Fin 7 => (leftRows.getD (k.val + 49) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 49) j.val) (inverse_49 j) (Fin.cases (motive := fun k : Fin 6 => (leftRows.getD (k.val + 50) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 50) j.val) (inverse_50 j) (Fin.cases (motive := fun k : Fin 5 => (leftRows.getD (k.val + 51) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 51) j.val) (inverse_51 j) (Fin.cases (motive := fun k : Fin 4 => (leftRows.getD (k.val + 52) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 52) j.val) (inverse_52 j) (Fin.cases (motive := fun k : Fin 3 => (leftRows.getD (k.val + 53) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 53) j.val) (inverse_53 j) (Fin.cases (motive := fun k : Fin 2 => (leftRows.getD (k.val + 54) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 54) j.val) (inverse_54 j) (Fin.cases (motive := fun k : Fin 1 => (leftRows.getD (k.val + 55) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 55) j.val) (inverse_55 j) (fun z : Fin 0 => Fin.elim0 z))))))))) index

end Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.PackedCompatibility
