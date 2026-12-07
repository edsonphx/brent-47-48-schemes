import Brent.Paper2.Residual.ActualAnchorPhysicalWitness
import Brent.Paper2.Residual.ActualAnchorNaturalMinorProduct

/-! Exact compatibility of witness columns and inverse rows 56 through 63.
Closed checks select each named array once before enumerating its entries. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.PackedCompatibility

open Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem minor_56 : ∀ i : Fin 172,
    minorCol56.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 56 := by
  decide +kernel

private theorem inverse_56 : ∀ j : Fin 172,
    leftRow56.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 56 j.val := by
  decide +kernel

private theorem minor_57 : ∀ i : Fin 172,
    minorCol57.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 57 := by
  decide +kernel

private theorem inverse_57 : ∀ j : Fin 172,
    leftRow57.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 57 j.val := by
  decide +kernel

private theorem minor_58 : ∀ i : Fin 172,
    minorCol58.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 58 := by
  decide +kernel

private theorem inverse_58 : ∀ j : Fin 172,
    leftRow58.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 58 j.val := by
  decide +kernel

private theorem minor_59 : ∀ i : Fin 172,
    minorCol59.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 59 := by
  decide +kernel

private theorem inverse_59 : ∀ j : Fin 172,
    leftRow59.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 59 j.val := by
  decide +kernel

private theorem minor_60 : ∀ i : Fin 172,
    minorCol60.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 60 := by
  decide +kernel

private theorem inverse_60 : ∀ j : Fin 172,
    leftRow60.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 60 j.val := by
  decide +kernel

private theorem minor_61 : ∀ i : Fin 172,
    minorCol61.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 61 := by
  decide +kernel

private theorem inverse_61 : ∀ j : Fin 172,
    leftRow61.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 61 j.val := by
  decide +kernel

private theorem minor_62 : ∀ i : Fin 172,
    minorCol62.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 62 := by
  decide +kernel

private theorem inverse_62 : ∀ j : Fin 172,
    leftRow62.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 62 j.val := by
  decide +kernel

private theorem minor_63 : ∀ i : Fin 172,
    minorCol63.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 63 := by
  decide +kernel

private theorem inverse_63 : ∀ j : Fin 172,
    leftRow63.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 63 j.val := by
  decide +kernel

theorem minor_columns_56_63 (index : Fin 8) : ∀ i : Fin 172,
    (minorCols.getD (index.val + 56) #[]).getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (index.val + 56) := by
  intro i
  exact (Fin.cases (motive := fun k : Fin 8 => (minorCols.getD (k.val + 56) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 56)) (minor_56 i) (Fin.cases (motive := fun k : Fin 7 => (minorCols.getD (k.val + 57) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 57)) (minor_57 i) (Fin.cases (motive := fun k : Fin 6 => (minorCols.getD (k.val + 58) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 58)) (minor_58 i) (Fin.cases (motive := fun k : Fin 5 => (minorCols.getD (k.val + 59) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 59)) (minor_59 i) (Fin.cases (motive := fun k : Fin 4 => (minorCols.getD (k.val + 60) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 60)) (minor_60 i) (Fin.cases (motive := fun k : Fin 3 => (minorCols.getD (k.val + 61) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 61)) (minor_61 i) (Fin.cases (motive := fun k : Fin 2 => (minorCols.getD (k.val + 62) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 62)) (minor_62 i) (Fin.cases (motive := fun k : Fin 1 => (minorCols.getD (k.val + 63) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 63)) (minor_63 i) (fun z : Fin 0 => Fin.elim0 z))))))))) index

theorem inverse_rows_56_63 (index : Fin 8) : ∀ j : Fin 172,
    (leftRows.getD (index.val + 56) #[]).getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows (index.val + 56) j.val := by
  intro j
  exact (Fin.cases (motive := fun k : Fin 8 => (leftRows.getD (k.val + 56) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 56) j.val) (inverse_56 j) (Fin.cases (motive := fun k : Fin 7 => (leftRows.getD (k.val + 57) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 57) j.val) (inverse_57 j) (Fin.cases (motive := fun k : Fin 6 => (leftRows.getD (k.val + 58) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 58) j.val) (inverse_58 j) (Fin.cases (motive := fun k : Fin 5 => (leftRows.getD (k.val + 59) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 59) j.val) (inverse_59 j) (Fin.cases (motive := fun k : Fin 4 => (leftRows.getD (k.val + 60) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 60) j.val) (inverse_60 j) (Fin.cases (motive := fun k : Fin 3 => (leftRows.getD (k.val + 61) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 61) j.val) (inverse_61 j) (Fin.cases (motive := fun k : Fin 2 => (leftRows.getD (k.val + 62) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 62) j.val) (inverse_62 j) (Fin.cases (motive := fun k : Fin 1 => (leftRows.getD (k.val + 63) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 63) j.val) (inverse_63 j) (fun z : Fin 0 => Fin.elim0 z))))))))) index

end Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.PackedCompatibility
