import Brent.Paper2.Residual.ActualAnchorPhysicalWitness
import Brent.Paper2.Residual.ActualAnchorNaturalMinorProduct

/-! Exact compatibility of witness columns and inverse rows 72 through 79.
Closed checks select each named array once before enumerating its entries. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.PackedCompatibility

open Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem minor_72 : ∀ i : Fin 172,
    minorCol72.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 72 := by
  decide +kernel

private theorem inverse_72 : ∀ j : Fin 172,
    leftRow72.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 72 j.val := by
  decide +kernel

private theorem minor_73 : ∀ i : Fin 172,
    minorCol73.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 73 := by
  decide +kernel

private theorem inverse_73 : ∀ j : Fin 172,
    leftRow73.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 73 j.val := by
  decide +kernel

private theorem minor_74 : ∀ i : Fin 172,
    minorCol74.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 74 := by
  decide +kernel

private theorem inverse_74 : ∀ j : Fin 172,
    leftRow74.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 74 j.val := by
  decide +kernel

private theorem minor_75 : ∀ i : Fin 172,
    minorCol75.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 75 := by
  decide +kernel

private theorem inverse_75 : ∀ j : Fin 172,
    leftRow75.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 75 j.val := by
  decide +kernel

private theorem minor_76 : ∀ i : Fin 172,
    minorCol76.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 76 := by
  decide +kernel

private theorem inverse_76 : ∀ j : Fin 172,
    leftRow76.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 76 j.val := by
  decide +kernel

private theorem minor_77 : ∀ i : Fin 172,
    minorCol77.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 77 := by
  decide +kernel

private theorem inverse_77 : ∀ j : Fin 172,
    leftRow77.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 77 j.val := by
  decide +kernel

private theorem minor_78 : ∀ i : Fin 172,
    minorCol78.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 78 := by
  decide +kernel

private theorem inverse_78 : ∀ j : Fin 172,
    leftRow78.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 78 j.val := by
  decide +kernel

private theorem minor_79 : ∀ i : Fin 172,
    minorCol79.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 79 := by
  decide +kernel

private theorem inverse_79 : ∀ j : Fin 172,
    leftRow79.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 79 j.val := by
  decide +kernel

theorem minor_columns_72_79 (index : Fin 8) : ∀ i : Fin 172,
    (minorCols.getD (index.val + 72) #[]).getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (index.val + 72) := by
  intro i
  exact (Fin.cases (motive := fun k : Fin 8 => (minorCols.getD (k.val + 72) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 72)) (minor_72 i) (Fin.cases (motive := fun k : Fin 7 => (minorCols.getD (k.val + 73) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 73)) (minor_73 i) (Fin.cases (motive := fun k : Fin 6 => (minorCols.getD (k.val + 74) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 74)) (minor_74 i) (Fin.cases (motive := fun k : Fin 5 => (minorCols.getD (k.val + 75) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 75)) (minor_75 i) (Fin.cases (motive := fun k : Fin 4 => (minorCols.getD (k.val + 76) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 76)) (minor_76 i) (Fin.cases (motive := fun k : Fin 3 => (minorCols.getD (k.val + 77) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 77)) (minor_77 i) (Fin.cases (motive := fun k : Fin 2 => (minorCols.getD (k.val + 78) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 78)) (minor_78 i) (Fin.cases (motive := fun k : Fin 1 => (minorCols.getD (k.val + 79) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 79)) (minor_79 i) (fun z : Fin 0 => Fin.elim0 z))))))))) index

theorem inverse_rows_72_79 (index : Fin 8) : ∀ j : Fin 172,
    (leftRows.getD (index.val + 72) #[]).getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows (index.val + 72) j.val := by
  intro j
  exact (Fin.cases (motive := fun k : Fin 8 => (leftRows.getD (k.val + 72) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 72) j.val) (inverse_72 j) (Fin.cases (motive := fun k : Fin 7 => (leftRows.getD (k.val + 73) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 73) j.val) (inverse_73 j) (Fin.cases (motive := fun k : Fin 6 => (leftRows.getD (k.val + 74) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 74) j.val) (inverse_74 j) (Fin.cases (motive := fun k : Fin 5 => (leftRows.getD (k.val + 75) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 75) j.val) (inverse_75 j) (Fin.cases (motive := fun k : Fin 4 => (leftRows.getD (k.val + 76) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 76) j.val) (inverse_76 j) (Fin.cases (motive := fun k : Fin 3 => (leftRows.getD (k.val + 77) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 77) j.val) (inverse_77 j) (Fin.cases (motive := fun k : Fin 2 => (leftRows.getD (k.val + 78) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 78) j.val) (inverse_78 j) (Fin.cases (motive := fun k : Fin 1 => (leftRows.getD (k.val + 79) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 79) j.val) (inverse_79 j) (fun z : Fin 0 => Fin.elim0 z))))))))) index

end Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.PackedCompatibility
