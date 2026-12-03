import Brent.Paper2.Residual.ActualAnchorPhysicalWitness
import Brent.Paper2.Residual.ActualAnchorNaturalMinorProduct

/-! Exact compatibility of witness columns and inverse rows 24 through 31.
Closed checks select each named array once before enumerating its entries. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.PackedCompatibility

open Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem minor_24 : ∀ i : Fin 172,
    minorCol24.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 24 := by
  decide +kernel

private theorem inverse_24 : ∀ j : Fin 172,
    leftRow24.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 24 j.val := by
  decide +kernel

private theorem minor_25 : ∀ i : Fin 172,
    minorCol25.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 25 := by
  decide +kernel

private theorem inverse_25 : ∀ j : Fin 172,
    leftRow25.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 25 j.val := by
  decide +kernel

private theorem minor_26 : ∀ i : Fin 172,
    minorCol26.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 26 := by
  decide +kernel

private theorem inverse_26 : ∀ j : Fin 172,
    leftRow26.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 26 j.val := by
  decide +kernel

private theorem minor_27 : ∀ i : Fin 172,
    minorCol27.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 27 := by
  decide +kernel

private theorem inverse_27 : ∀ j : Fin 172,
    leftRow27.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 27 j.val := by
  decide +kernel

private theorem minor_28 : ∀ i : Fin 172,
    minorCol28.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 28 := by
  decide +kernel

private theorem inverse_28 : ∀ j : Fin 172,
    leftRow28.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 28 j.val := by
  decide +kernel

private theorem minor_29 : ∀ i : Fin 172,
    minorCol29.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 29 := by
  decide +kernel

private theorem inverse_29 : ∀ j : Fin 172,
    leftRow29.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 29 j.val := by
  decide +kernel

private theorem minor_30 : ∀ i : Fin 172,
    minorCol30.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 30 := by
  decide +kernel

private theorem inverse_30 : ∀ j : Fin 172,
    leftRow30.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 30 j.val := by
  decide +kernel

private theorem minor_31 : ∀ i : Fin 172,
    minorCol31.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 31 := by
  decide +kernel

private theorem inverse_31 : ∀ j : Fin 172,
    leftRow31.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 31 j.val := by
  decide +kernel

theorem minor_columns_24_31 (index : Fin 8) : ∀ i : Fin 172,
    (minorCols.getD (index.val + 24) #[]).getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (index.val + 24) := by
  intro i
  exact (Fin.cases (motive := fun k : Fin 8 => (minorCols.getD (k.val + 24) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 24)) (minor_24 i) (Fin.cases (motive := fun k : Fin 7 => (minorCols.getD (k.val + 25) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 25)) (minor_25 i) (Fin.cases (motive := fun k : Fin 6 => (minorCols.getD (k.val + 26) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 26)) (minor_26 i) (Fin.cases (motive := fun k : Fin 5 => (minorCols.getD (k.val + 27) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 27)) (minor_27 i) (Fin.cases (motive := fun k : Fin 4 => (minorCols.getD (k.val + 28) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 28)) (minor_28 i) (Fin.cases (motive := fun k : Fin 3 => (minorCols.getD (k.val + 29) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 29)) (minor_29 i) (Fin.cases (motive := fun k : Fin 2 => (minorCols.getD (k.val + 30) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 30)) (minor_30 i) (Fin.cases (motive := fun k : Fin 1 => (minorCols.getD (k.val + 31) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 31)) (minor_31 i) (fun z : Fin 0 => Fin.elim0 z))))))))) index

theorem inverse_rows_24_31 (index : Fin 8) : ∀ j : Fin 172,
    (leftRows.getD (index.val + 24) #[]).getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows (index.val + 24) j.val := by
  intro j
  exact (Fin.cases (motive := fun k : Fin 8 => (leftRows.getD (k.val + 24) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 24) j.val) (inverse_24 j) (Fin.cases (motive := fun k : Fin 7 => (leftRows.getD (k.val + 25) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 25) j.val) (inverse_25 j) (Fin.cases (motive := fun k : Fin 6 => (leftRows.getD (k.val + 26) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 26) j.val) (inverse_26 j) (Fin.cases (motive := fun k : Fin 5 => (leftRows.getD (k.val + 27) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 27) j.val) (inverse_27 j) (Fin.cases (motive := fun k : Fin 4 => (leftRows.getD (k.val + 28) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 28) j.val) (inverse_28 j) (Fin.cases (motive := fun k : Fin 3 => (leftRows.getD (k.val + 29) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 29) j.val) (inverse_29 j) (Fin.cases (motive := fun k : Fin 2 => (leftRows.getD (k.val + 30) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 30) j.val) (inverse_30 j) (Fin.cases (motive := fun k : Fin 1 => (leftRows.getD (k.val + 31) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 31) j.val) (inverse_31 j) (fun z : Fin 0 => Fin.elim0 z))))))))) index

end Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.PackedCompatibility
