import Brent.Paper2.Residual.ActualAnchorPhysicalWitness
import Brent.Paper2.Residual.ActualAnchorNaturalMinorProduct

/-! Exact compatibility of witness columns and inverse rows 64 through 71.
Closed checks select each named array once before enumerating its entries. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.PackedCompatibility

open Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem minor_64 : ∀ i : Fin 172,
    minorCol64.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 64 := by
  decide +kernel

private theorem inverse_64 : ∀ j : Fin 172,
    leftRow64.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 64 j.val := by
  decide +kernel

private theorem minor_65 : ∀ i : Fin 172,
    minorCol65.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 65 := by
  decide +kernel

private theorem inverse_65 : ∀ j : Fin 172,
    leftRow65.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 65 j.val := by
  decide +kernel

private theorem minor_66 : ∀ i : Fin 172,
    minorCol66.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 66 := by
  decide +kernel

private theorem inverse_66 : ∀ j : Fin 172,
    leftRow66.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 66 j.val := by
  decide +kernel

private theorem minor_67 : ∀ i : Fin 172,
    minorCol67.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 67 := by
  decide +kernel

private theorem inverse_67 : ∀ j : Fin 172,
    leftRow67.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 67 j.val := by
  decide +kernel

private theorem minor_68 : ∀ i : Fin 172,
    minorCol68.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 68 := by
  decide +kernel

private theorem inverse_68 : ∀ j : Fin 172,
    leftRow68.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 68 j.val := by
  decide +kernel

private theorem minor_69 : ∀ i : Fin 172,
    minorCol69.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 69 := by
  decide +kernel

private theorem inverse_69 : ∀ j : Fin 172,
    leftRow69.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 69 j.val := by
  decide +kernel

private theorem minor_70 : ∀ i : Fin 172,
    minorCol70.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 70 := by
  decide +kernel

private theorem inverse_70 : ∀ j : Fin 172,
    leftRow70.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 70 j.val := by
  decide +kernel

private theorem minor_71 : ∀ i : Fin 172,
    minorCol71.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 71 := by
  decide +kernel

private theorem inverse_71 : ∀ j : Fin 172,
    leftRow71.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 71 j.val := by
  decide +kernel

theorem minor_columns_64_71 (index : Fin 8) : ∀ i : Fin 172,
    (minorCols.getD (index.val + 64) #[]).getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (index.val + 64) := by
  intro i
  exact (Fin.cases (motive := fun k : Fin 8 => (minorCols.getD (k.val + 64) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 64)) (minor_64 i) (Fin.cases (motive := fun k : Fin 7 => (minorCols.getD (k.val + 65) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 65)) (minor_65 i) (Fin.cases (motive := fun k : Fin 6 => (minorCols.getD (k.val + 66) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 66)) (minor_66 i) (Fin.cases (motive := fun k : Fin 5 => (minorCols.getD (k.val + 67) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 67)) (minor_67 i) (Fin.cases (motive := fun k : Fin 4 => (minorCols.getD (k.val + 68) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 68)) (minor_68 i) (Fin.cases (motive := fun k : Fin 3 => (minorCols.getD (k.val + 69) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 69)) (minor_69 i) (Fin.cases (motive := fun k : Fin 2 => (minorCols.getD (k.val + 70) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 70)) (minor_70 i) (Fin.cases (motive := fun k : Fin 1 => (minorCols.getD (k.val + 71) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 71)) (minor_71 i) (fun z : Fin 0 => Fin.elim0 z))))))))) index

theorem inverse_rows_64_71 (index : Fin 8) : ∀ j : Fin 172,
    (leftRows.getD (index.val + 64) #[]).getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows (index.val + 64) j.val := by
  intro j
  exact (Fin.cases (motive := fun k : Fin 8 => (leftRows.getD (k.val + 64) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 64) j.val) (inverse_64 j) (Fin.cases (motive := fun k : Fin 7 => (leftRows.getD (k.val + 65) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 65) j.val) (inverse_65 j) (Fin.cases (motive := fun k : Fin 6 => (leftRows.getD (k.val + 66) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 66) j.val) (inverse_66 j) (Fin.cases (motive := fun k : Fin 5 => (leftRows.getD (k.val + 67) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 67) j.val) (inverse_67 j) (Fin.cases (motive := fun k : Fin 4 => (leftRows.getD (k.val + 68) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 68) j.val) (inverse_68 j) (Fin.cases (motive := fun k : Fin 3 => (leftRows.getD (k.val + 69) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 69) j.val) (inverse_69 j) (Fin.cases (motive := fun k : Fin 2 => (leftRows.getD (k.val + 70) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 70) j.val) (inverse_70 j) (Fin.cases (motive := fun k : Fin 1 => (leftRows.getD (k.val + 71) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 71) j.val) (inverse_71 j) (fun z : Fin 0 => Fin.elim0 z))))))))) index

end Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.PackedCompatibility
