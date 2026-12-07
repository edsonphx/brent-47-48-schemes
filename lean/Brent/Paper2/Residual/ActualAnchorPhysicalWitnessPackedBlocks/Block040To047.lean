import Brent.Paper2.Residual.ActualAnchorPhysicalWitness
import Brent.Paper2.Residual.ActualAnchorNaturalMinorProduct

/-! Exact compatibility of witness columns and inverse rows 40 through 47.
Closed checks select each named array once before enumerating its entries. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.PackedCompatibility

open Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem minor_40 : ∀ i : Fin 172,
    minorCol40.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 40 := by
  decide +kernel

private theorem inverse_40 : ∀ j : Fin 172,
    leftRow40.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 40 j.val := by
  decide +kernel

private theorem minor_41 : ∀ i : Fin 172,
    minorCol41.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 41 := by
  decide +kernel

private theorem inverse_41 : ∀ j : Fin 172,
    leftRow41.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 41 j.val := by
  decide +kernel

private theorem minor_42 : ∀ i : Fin 172,
    minorCol42.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 42 := by
  decide +kernel

private theorem inverse_42 : ∀ j : Fin 172,
    leftRow42.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 42 j.val := by
  decide +kernel

private theorem minor_43 : ∀ i : Fin 172,
    minorCol43.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 43 := by
  decide +kernel

private theorem inverse_43 : ∀ j : Fin 172,
    leftRow43.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 43 j.val := by
  decide +kernel

private theorem minor_44 : ∀ i : Fin 172,
    minorCol44.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 44 := by
  decide +kernel

private theorem inverse_44 : ∀ j : Fin 172,
    leftRow44.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 44 j.val := by
  decide +kernel

private theorem minor_45 : ∀ i : Fin 172,
    minorCol45.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 45 := by
  decide +kernel

private theorem inverse_45 : ∀ j : Fin 172,
    leftRow45.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 45 j.val := by
  decide +kernel

private theorem minor_46 : ∀ i : Fin 172,
    minorCol46.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 46 := by
  decide +kernel

private theorem inverse_46 : ∀ j : Fin 172,
    leftRow46.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 46 j.val := by
  decide +kernel

private theorem minor_47 : ∀ i : Fin 172,
    minorCol47.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 47 := by
  decide +kernel

private theorem inverse_47 : ∀ j : Fin 172,
    leftRow47.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 47 j.val := by
  decide +kernel

theorem minor_columns_40_47 (index : Fin 8) : ∀ i : Fin 172,
    (minorCols.getD (index.val + 40) #[]).getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (index.val + 40) := by
  intro i
  exact (Fin.cases (motive := fun k : Fin 8 => (minorCols.getD (k.val + 40) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 40)) (minor_40 i) (Fin.cases (motive := fun k : Fin 7 => (minorCols.getD (k.val + 41) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 41)) (minor_41 i) (Fin.cases (motive := fun k : Fin 6 => (minorCols.getD (k.val + 42) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 42)) (minor_42 i) (Fin.cases (motive := fun k : Fin 5 => (minorCols.getD (k.val + 43) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 43)) (minor_43 i) (Fin.cases (motive := fun k : Fin 4 => (minorCols.getD (k.val + 44) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 44)) (minor_44 i) (Fin.cases (motive := fun k : Fin 3 => (minorCols.getD (k.val + 45) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 45)) (minor_45 i) (Fin.cases (motive := fun k : Fin 2 => (minorCols.getD (k.val + 46) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 46)) (minor_46 i) (Fin.cases (motive := fun k : Fin 1 => (minorCols.getD (k.val + 47) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 47)) (minor_47 i) (fun z : Fin 0 => Fin.elim0 z))))))))) index

theorem inverse_rows_40_47 (index : Fin 8) : ∀ j : Fin 172,
    (leftRows.getD (index.val + 40) #[]).getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows (index.val + 40) j.val := by
  intro j
  exact (Fin.cases (motive := fun k : Fin 8 => (leftRows.getD (k.val + 40) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 40) j.val) (inverse_40 j) (Fin.cases (motive := fun k : Fin 7 => (leftRows.getD (k.val + 41) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 41) j.val) (inverse_41 j) (Fin.cases (motive := fun k : Fin 6 => (leftRows.getD (k.val + 42) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 42) j.val) (inverse_42 j) (Fin.cases (motive := fun k : Fin 5 => (leftRows.getD (k.val + 43) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 43) j.val) (inverse_43 j) (Fin.cases (motive := fun k : Fin 4 => (leftRows.getD (k.val + 44) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 44) j.val) (inverse_44 j) (Fin.cases (motive := fun k : Fin 3 => (leftRows.getD (k.val + 45) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 45) j.val) (inverse_45 j) (Fin.cases (motive := fun k : Fin 2 => (leftRows.getD (k.val + 46) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 46) j.val) (inverse_46 j) (Fin.cases (motive := fun k : Fin 1 => (leftRows.getD (k.val + 47) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 47) j.val) (inverse_47 j) (fun z : Fin 0 => Fin.elim0 z))))))))) index

end Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.PackedCompatibility
