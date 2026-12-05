import Brent.Paper2.Residual.ActualAnchorPhysicalWitness
import Brent.Paper2.Residual.ActualAnchorNaturalMinorProduct

/-! Exact compatibility of witness columns and inverse rows 80 through 87.
Closed checks select each named array once before enumerating its entries. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.PackedCompatibility

open Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem minor_80 : ∀ i : Fin 172,
    minorCol80.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 80 := by
  decide +kernel

private theorem inverse_80 : ∀ j : Fin 172,
    leftRow80.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 80 j.val := by
  decide +kernel

private theorem minor_81 : ∀ i : Fin 172,
    minorCol81.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 81 := by
  decide +kernel

private theorem inverse_81 : ∀ j : Fin 172,
    leftRow81.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 81 j.val := by
  decide +kernel

private theorem minor_82 : ∀ i : Fin 172,
    minorCol82.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 82 := by
  decide +kernel

private theorem inverse_82 : ∀ j : Fin 172,
    leftRow82.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 82 j.val := by
  decide +kernel

private theorem minor_83 : ∀ i : Fin 172,
    minorCol83.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 83 := by
  decide +kernel

private theorem inverse_83 : ∀ j : Fin 172,
    leftRow83.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 83 j.val := by
  decide +kernel

private theorem minor_84 : ∀ i : Fin 172,
    minorCol84.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 84 := by
  decide +kernel

private theorem inverse_84 : ∀ j : Fin 172,
    leftRow84.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 84 j.val := by
  decide +kernel

private theorem minor_85 : ∀ i : Fin 172,
    minorCol85.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 85 := by
  decide +kernel

private theorem inverse_85 : ∀ j : Fin 172,
    leftRow85.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 85 j.val := by
  decide +kernel

private theorem minor_86 : ∀ i : Fin 172,
    minorCol86.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 86 := by
  decide +kernel

private theorem inverse_86 : ∀ j : Fin 172,
    leftRow86.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 86 j.val := by
  decide +kernel

private theorem minor_87 : ∀ i : Fin 172,
    minorCol87.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 87 := by
  decide +kernel

private theorem inverse_87 : ∀ j : Fin 172,
    leftRow87.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 87 j.val := by
  decide +kernel

theorem minor_columns_80_87 (index : Fin 8) : ∀ i : Fin 172,
    (minorCols.getD (index.val + 80) #[]).getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (index.val + 80) := by
  intro i
  exact (Fin.cases (motive := fun k : Fin 8 => (minorCols.getD (k.val + 80) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 80)) (minor_80 i) (Fin.cases (motive := fun k : Fin 7 => (minorCols.getD (k.val + 81) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 81)) (minor_81 i) (Fin.cases (motive := fun k : Fin 6 => (minorCols.getD (k.val + 82) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 82)) (minor_82 i) (Fin.cases (motive := fun k : Fin 5 => (minorCols.getD (k.val + 83) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 83)) (minor_83 i) (Fin.cases (motive := fun k : Fin 4 => (minorCols.getD (k.val + 84) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 84)) (minor_84 i) (Fin.cases (motive := fun k : Fin 3 => (minorCols.getD (k.val + 85) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 85)) (minor_85 i) (Fin.cases (motive := fun k : Fin 2 => (minorCols.getD (k.val + 86) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 86)) (minor_86 i) (Fin.cases (motive := fun k : Fin 1 => (minorCols.getD (k.val + 87) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 87)) (minor_87 i) (fun z : Fin 0 => Fin.elim0 z))))))))) index

theorem inverse_rows_80_87 (index : Fin 8) : ∀ j : Fin 172,
    (leftRows.getD (index.val + 80) #[]).getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows (index.val + 80) j.val := by
  intro j
  exact (Fin.cases (motive := fun k : Fin 8 => (leftRows.getD (k.val + 80) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 80) j.val) (inverse_80 j) (Fin.cases (motive := fun k : Fin 7 => (leftRows.getD (k.val + 81) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 81) j.val) (inverse_81 j) (Fin.cases (motive := fun k : Fin 6 => (leftRows.getD (k.val + 82) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 82) j.val) (inverse_82 j) (Fin.cases (motive := fun k : Fin 5 => (leftRows.getD (k.val + 83) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 83) j.val) (inverse_83 j) (Fin.cases (motive := fun k : Fin 4 => (leftRows.getD (k.val + 84) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 84) j.val) (inverse_84 j) (Fin.cases (motive := fun k : Fin 3 => (leftRows.getD (k.val + 85) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 85) j.val) (inverse_85 j) (Fin.cases (motive := fun k : Fin 2 => (leftRows.getD (k.val + 86) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 86) j.val) (inverse_86 j) (Fin.cases (motive := fun k : Fin 1 => (leftRows.getD (k.val + 87) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 87) j.val) (inverse_87 j) (fun z : Fin 0 => Fin.elim0 z))))))))) index

end Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.PackedCompatibility
