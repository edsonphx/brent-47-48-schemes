import Brent.Paper2.Residual.ActualAnchorPhysicalWitness
import Brent.Paper2.Residual.ActualAnchorNaturalMinorProduct

/-! Exact compatibility of witness columns and inverse rows 120 through 127.
Closed checks select each named array once before enumerating its entries. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.PackedCompatibility

open Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem minor_120 : ∀ i : Fin 172,
    minorCol120.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 120 := by
  decide +kernel

private theorem inverse_120 : ∀ j : Fin 172,
    leftRow120.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 120 j.val := by
  decide +kernel

private theorem minor_121 : ∀ i : Fin 172,
    minorCol121.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 121 := by
  decide +kernel

private theorem inverse_121 : ∀ j : Fin 172,
    leftRow121.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 121 j.val := by
  decide +kernel

private theorem minor_122 : ∀ i : Fin 172,
    minorCol122.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 122 := by
  decide +kernel

private theorem inverse_122 : ∀ j : Fin 172,
    leftRow122.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 122 j.val := by
  decide +kernel

private theorem minor_123 : ∀ i : Fin 172,
    minorCol123.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 123 := by
  decide +kernel

private theorem inverse_123 : ∀ j : Fin 172,
    leftRow123.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 123 j.val := by
  decide +kernel

private theorem minor_124 : ∀ i : Fin 172,
    minorCol124.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 124 := by
  decide +kernel

private theorem inverse_124 : ∀ j : Fin 172,
    leftRow124.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 124 j.val := by
  decide +kernel

private theorem minor_125 : ∀ i : Fin 172,
    minorCol125.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 125 := by
  decide +kernel

private theorem inverse_125 : ∀ j : Fin 172,
    leftRow125.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 125 j.val := by
  decide +kernel

private theorem minor_126 : ∀ i : Fin 172,
    minorCol126.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 126 := by
  decide +kernel

private theorem inverse_126 : ∀ j : Fin 172,
    leftRow126.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 126 j.val := by
  decide +kernel

private theorem minor_127 : ∀ i : Fin 172,
    minorCol127.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 127 := by
  decide +kernel

private theorem inverse_127 : ∀ j : Fin 172,
    leftRow127.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 127 j.val := by
  decide +kernel

theorem minor_columns_120_127 (index : Fin 8) : ∀ i : Fin 172,
    (minorCols.getD (index.val + 120) #[]).getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (index.val + 120) := by
  intro i
  exact (Fin.cases (motive := fun k : Fin 8 => (minorCols.getD (k.val + 120) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 120)) (minor_120 i) (Fin.cases (motive := fun k : Fin 7 => (minorCols.getD (k.val + 121) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 121)) (minor_121 i) (Fin.cases (motive := fun k : Fin 6 => (minorCols.getD (k.val + 122) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 122)) (minor_122 i) (Fin.cases (motive := fun k : Fin 5 => (minorCols.getD (k.val + 123) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 123)) (minor_123 i) (Fin.cases (motive := fun k : Fin 4 => (minorCols.getD (k.val + 124) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 124)) (minor_124 i) (Fin.cases (motive := fun k : Fin 3 => (minorCols.getD (k.val + 125) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 125)) (minor_125 i) (Fin.cases (motive := fun k : Fin 2 => (minorCols.getD (k.val + 126) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 126)) (minor_126 i) (Fin.cases (motive := fun k : Fin 1 => (minorCols.getD (k.val + 127) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 127)) (minor_127 i) (fun z : Fin 0 => Fin.elim0 z))))))))) index

theorem inverse_rows_120_127 (index : Fin 8) : ∀ j : Fin 172,
    (leftRows.getD (index.val + 120) #[]).getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows (index.val + 120) j.val := by
  intro j
  exact (Fin.cases (motive := fun k : Fin 8 => (leftRows.getD (k.val + 120) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 120) j.val) (inverse_120 j) (Fin.cases (motive := fun k : Fin 7 => (leftRows.getD (k.val + 121) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 121) j.val) (inverse_121 j) (Fin.cases (motive := fun k : Fin 6 => (leftRows.getD (k.val + 122) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 122) j.val) (inverse_122 j) (Fin.cases (motive := fun k : Fin 5 => (leftRows.getD (k.val + 123) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 123) j.val) (inverse_123 j) (Fin.cases (motive := fun k : Fin 4 => (leftRows.getD (k.val + 124) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 124) j.val) (inverse_124 j) (Fin.cases (motive := fun k : Fin 3 => (leftRows.getD (k.val + 125) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 125) j.val) (inverse_125 j) (Fin.cases (motive := fun k : Fin 2 => (leftRows.getD (k.val + 126) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 126) j.val) (inverse_126 j) (Fin.cases (motive := fun k : Fin 1 => (leftRows.getD (k.val + 127) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 127) j.val) (inverse_127 j) (fun z : Fin 0 => Fin.elim0 z))))))))) index

end Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.PackedCompatibility
