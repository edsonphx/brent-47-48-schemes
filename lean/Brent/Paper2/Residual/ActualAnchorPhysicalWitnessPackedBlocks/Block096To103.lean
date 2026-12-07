import Brent.Paper2.Residual.ActualAnchorPhysicalWitness
import Brent.Paper2.Residual.ActualAnchorNaturalMinorProduct

/-! Exact compatibility of witness columns and inverse rows 96 through 103.
Closed checks select each named array once before enumerating its entries. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.PackedCompatibility

open Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem minor_96 : ∀ i : Fin 172,
    minorCol96.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 96 := by
  decide +kernel

private theorem inverse_96 : ∀ j : Fin 172,
    leftRow96.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 96 j.val := by
  decide +kernel

private theorem minor_97 : ∀ i : Fin 172,
    minorCol97.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 97 := by
  decide +kernel

private theorem inverse_97 : ∀ j : Fin 172,
    leftRow97.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 97 j.val := by
  decide +kernel

private theorem minor_98 : ∀ i : Fin 172,
    minorCol98.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 98 := by
  decide +kernel

private theorem inverse_98 : ∀ j : Fin 172,
    leftRow98.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 98 j.val := by
  decide +kernel

private theorem minor_99 : ∀ i : Fin 172,
    minorCol99.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 99 := by
  decide +kernel

private theorem inverse_99 : ∀ j : Fin 172,
    leftRow99.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 99 j.val := by
  decide +kernel

private theorem minor_100 : ∀ i : Fin 172,
    minorCol100.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 100 := by
  decide +kernel

private theorem inverse_100 : ∀ j : Fin 172,
    leftRow100.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 100 j.val := by
  decide +kernel

private theorem minor_101 : ∀ i : Fin 172,
    minorCol101.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 101 := by
  decide +kernel

private theorem inverse_101 : ∀ j : Fin 172,
    leftRow101.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 101 j.val := by
  decide +kernel

private theorem minor_102 : ∀ i : Fin 172,
    minorCol102.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 102 := by
  decide +kernel

private theorem inverse_102 : ∀ j : Fin 172,
    leftRow102.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 102 j.val := by
  decide +kernel

private theorem minor_103 : ∀ i : Fin 172,
    minorCol103.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 103 := by
  decide +kernel

private theorem inverse_103 : ∀ j : Fin 172,
    leftRow103.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 103 j.val := by
  decide +kernel

theorem minor_columns_96_103 (index : Fin 8) : ∀ i : Fin 172,
    (minorCols.getD (index.val + 96) #[]).getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (index.val + 96) := by
  intro i
  exact (Fin.cases (motive := fun k : Fin 8 => (minorCols.getD (k.val + 96) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 96)) (minor_96 i) (Fin.cases (motive := fun k : Fin 7 => (minorCols.getD (k.val + 97) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 97)) (minor_97 i) (Fin.cases (motive := fun k : Fin 6 => (minorCols.getD (k.val + 98) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 98)) (minor_98 i) (Fin.cases (motive := fun k : Fin 5 => (minorCols.getD (k.val + 99) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 99)) (minor_99 i) (Fin.cases (motive := fun k : Fin 4 => (minorCols.getD (k.val + 100) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 100)) (minor_100 i) (Fin.cases (motive := fun k : Fin 3 => (minorCols.getD (k.val + 101) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 101)) (minor_101 i) (Fin.cases (motive := fun k : Fin 2 => (minorCols.getD (k.val + 102) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 102)) (minor_102 i) (Fin.cases (motive := fun k : Fin 1 => (minorCols.getD (k.val + 103) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 103)) (minor_103 i) (fun z : Fin 0 => Fin.elim0 z))))))))) index

theorem inverse_rows_96_103 (index : Fin 8) : ∀ j : Fin 172,
    (leftRows.getD (index.val + 96) #[]).getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows (index.val + 96) j.val := by
  intro j
  exact (Fin.cases (motive := fun k : Fin 8 => (leftRows.getD (k.val + 96) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 96) j.val) (inverse_96 j) (Fin.cases (motive := fun k : Fin 7 => (leftRows.getD (k.val + 97) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 97) j.val) (inverse_97 j) (Fin.cases (motive := fun k : Fin 6 => (leftRows.getD (k.val + 98) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 98) j.val) (inverse_98 j) (Fin.cases (motive := fun k : Fin 5 => (leftRows.getD (k.val + 99) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 99) j.val) (inverse_99 j) (Fin.cases (motive := fun k : Fin 4 => (leftRows.getD (k.val + 100) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 100) j.val) (inverse_100 j) (Fin.cases (motive := fun k : Fin 3 => (leftRows.getD (k.val + 101) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 101) j.val) (inverse_101 j) (Fin.cases (motive := fun k : Fin 2 => (leftRows.getD (k.val + 102) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 102) j.val) (inverse_102 j) (Fin.cases (motive := fun k : Fin 1 => (leftRows.getD (k.val + 103) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 103) j.val) (inverse_103 j) (fun z : Fin 0 => Fin.elim0 z))))))))) index

end Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.PackedCompatibility
