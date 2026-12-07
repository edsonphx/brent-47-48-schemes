import Brent.Paper2.Residual.ActualAnchorPhysicalWitness
import Brent.Paper2.Residual.ActualAnchorNaturalMinorProduct

/-! Exact compatibility of witness columns and inverse rows 160 through 167.
Closed checks select each named array once before enumerating its entries. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.PackedCompatibility

open Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem minor_160 : ∀ i : Fin 172,
    minorCol160.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 160 := by
  decide +kernel

private theorem inverse_160 : ∀ j : Fin 172,
    leftRow160.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 160 j.val := by
  decide +kernel

private theorem minor_161 : ∀ i : Fin 172,
    minorCol161.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 161 := by
  decide +kernel

private theorem inverse_161 : ∀ j : Fin 172,
    leftRow161.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 161 j.val := by
  decide +kernel

private theorem minor_162 : ∀ i : Fin 172,
    minorCol162.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 162 := by
  decide +kernel

private theorem inverse_162 : ∀ j : Fin 172,
    leftRow162.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 162 j.val := by
  decide +kernel

private theorem minor_163 : ∀ i : Fin 172,
    minorCol163.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 163 := by
  decide +kernel

private theorem inverse_163 : ∀ j : Fin 172,
    leftRow163.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 163 j.val := by
  decide +kernel

private theorem minor_164 : ∀ i : Fin 172,
    minorCol164.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 164 := by
  decide +kernel

private theorem inverse_164 : ∀ j : Fin 172,
    leftRow164.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 164 j.val := by
  decide +kernel

private theorem minor_165 : ∀ i : Fin 172,
    minorCol165.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 165 := by
  decide +kernel

private theorem inverse_165 : ∀ j : Fin 172,
    leftRow165.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 165 j.val := by
  decide +kernel

private theorem minor_166 : ∀ i : Fin 172,
    minorCol166.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 166 := by
  decide +kernel

private theorem inverse_166 : ∀ j : Fin 172,
    leftRow166.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 166 j.val := by
  decide +kernel

private theorem minor_167 : ∀ i : Fin 172,
    minorCol167.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 167 := by
  decide +kernel

private theorem inverse_167 : ∀ j : Fin 172,
    leftRow167.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 167 j.val := by
  decide +kernel

theorem minor_columns_160_167 (index : Fin 8) : ∀ i : Fin 172,
    (minorCols.getD (index.val + 160) #[]).getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (index.val + 160) := by
  intro i
  exact (Fin.cases (motive := fun k : Fin 8 => (minorCols.getD (k.val + 160) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 160)) (minor_160 i) (Fin.cases (motive := fun k : Fin 7 => (minorCols.getD (k.val + 161) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 161)) (minor_161 i) (Fin.cases (motive := fun k : Fin 6 => (minorCols.getD (k.val + 162) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 162)) (minor_162 i) (Fin.cases (motive := fun k : Fin 5 => (minorCols.getD (k.val + 163) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 163)) (minor_163 i) (Fin.cases (motive := fun k : Fin 4 => (minorCols.getD (k.val + 164) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 164)) (minor_164 i) (Fin.cases (motive := fun k : Fin 3 => (minorCols.getD (k.val + 165) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 165)) (minor_165 i) (Fin.cases (motive := fun k : Fin 2 => (minorCols.getD (k.val + 166) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 166)) (minor_166 i) (Fin.cases (motive := fun k : Fin 1 => (minorCols.getD (k.val + 167) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 167)) (minor_167 i) (fun z : Fin 0 => Fin.elim0 z))))))))) index

theorem inverse_rows_160_167 (index : Fin 8) : ∀ j : Fin 172,
    (leftRows.getD (index.val + 160) #[]).getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows (index.val + 160) j.val := by
  intro j
  exact (Fin.cases (motive := fun k : Fin 8 => (leftRows.getD (k.val + 160) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 160) j.val) (inverse_160 j) (Fin.cases (motive := fun k : Fin 7 => (leftRows.getD (k.val + 161) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 161) j.val) (inverse_161 j) (Fin.cases (motive := fun k : Fin 6 => (leftRows.getD (k.val + 162) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 162) j.val) (inverse_162 j) (Fin.cases (motive := fun k : Fin 5 => (leftRows.getD (k.val + 163) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 163) j.val) (inverse_163 j) (Fin.cases (motive := fun k : Fin 4 => (leftRows.getD (k.val + 164) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 164) j.val) (inverse_164 j) (Fin.cases (motive := fun k : Fin 3 => (leftRows.getD (k.val + 165) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 165) j.val) (inverse_165 j) (Fin.cases (motive := fun k : Fin 2 => (leftRows.getD (k.val + 166) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 166) j.val) (inverse_166 j) (Fin.cases (motive := fun k : Fin 1 => (leftRows.getD (k.val + 167) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 167) j.val) (inverse_167 j) (fun z : Fin 0 => Fin.elim0 z))))))))) index

end Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.PackedCompatibility
