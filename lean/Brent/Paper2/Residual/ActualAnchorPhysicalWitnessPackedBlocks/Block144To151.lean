import Brent.Paper2.Residual.ActualAnchorPhysicalWitness
import Brent.Paper2.Residual.ActualAnchorNaturalMinorProduct

/-! Exact compatibility of witness columns and inverse rows 144 through 151.
Closed checks select each named array once before enumerating its entries. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.PackedCompatibility

open Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem minor_144 : ∀ i : Fin 172,
    minorCol144.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 144 := by
  decide +kernel

private theorem inverse_144 : ∀ j : Fin 172,
    leftRow144.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 144 j.val := by
  decide +kernel

private theorem minor_145 : ∀ i : Fin 172,
    minorCol145.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 145 := by
  decide +kernel

private theorem inverse_145 : ∀ j : Fin 172,
    leftRow145.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 145 j.val := by
  decide +kernel

private theorem minor_146 : ∀ i : Fin 172,
    minorCol146.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 146 := by
  decide +kernel

private theorem inverse_146 : ∀ j : Fin 172,
    leftRow146.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 146 j.val := by
  decide +kernel

private theorem minor_147 : ∀ i : Fin 172,
    minorCol147.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 147 := by
  decide +kernel

private theorem inverse_147 : ∀ j : Fin 172,
    leftRow147.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 147 j.val := by
  decide +kernel

private theorem minor_148 : ∀ i : Fin 172,
    minorCol148.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 148 := by
  decide +kernel

private theorem inverse_148 : ∀ j : Fin 172,
    leftRow148.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 148 j.val := by
  decide +kernel

private theorem minor_149 : ∀ i : Fin 172,
    minorCol149.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 149 := by
  decide +kernel

private theorem inverse_149 : ∀ j : Fin 172,
    leftRow149.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 149 j.val := by
  decide +kernel

private theorem minor_150 : ∀ i : Fin 172,
    minorCol150.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 150 := by
  decide +kernel

private theorem inverse_150 : ∀ j : Fin 172,
    leftRow150.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 150 j.val := by
  decide +kernel

private theorem minor_151 : ∀ i : Fin 172,
    minorCol151.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 151 := by
  decide +kernel

private theorem inverse_151 : ∀ j : Fin 172,
    leftRow151.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 151 j.val := by
  decide +kernel

theorem minor_columns_144_151 (index : Fin 8) : ∀ i : Fin 172,
    (minorCols.getD (index.val + 144) #[]).getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (index.val + 144) := by
  intro i
  exact (Fin.cases (motive := fun k : Fin 8 => (minorCols.getD (k.val + 144) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 144)) (minor_144 i) (Fin.cases (motive := fun k : Fin 7 => (minorCols.getD (k.val + 145) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 145)) (minor_145 i) (Fin.cases (motive := fun k : Fin 6 => (minorCols.getD (k.val + 146) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 146)) (minor_146 i) (Fin.cases (motive := fun k : Fin 5 => (minorCols.getD (k.val + 147) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 147)) (minor_147 i) (Fin.cases (motive := fun k : Fin 4 => (minorCols.getD (k.val + 148) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 148)) (minor_148 i) (Fin.cases (motive := fun k : Fin 3 => (minorCols.getD (k.val + 149) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 149)) (minor_149 i) (Fin.cases (motive := fun k : Fin 2 => (minorCols.getD (k.val + 150) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 150)) (minor_150 i) (Fin.cases (motive := fun k : Fin 1 => (minorCols.getD (k.val + 151) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 151)) (minor_151 i) (fun z : Fin 0 => Fin.elim0 z))))))))) index

theorem inverse_rows_144_151 (index : Fin 8) : ∀ j : Fin 172,
    (leftRows.getD (index.val + 144) #[]).getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows (index.val + 144) j.val := by
  intro j
  exact (Fin.cases (motive := fun k : Fin 8 => (leftRows.getD (k.val + 144) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 144) j.val) (inverse_144 j) (Fin.cases (motive := fun k : Fin 7 => (leftRows.getD (k.val + 145) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 145) j.val) (inverse_145 j) (Fin.cases (motive := fun k : Fin 6 => (leftRows.getD (k.val + 146) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 146) j.val) (inverse_146 j) (Fin.cases (motive := fun k : Fin 5 => (leftRows.getD (k.val + 147) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 147) j.val) (inverse_147 j) (Fin.cases (motive := fun k : Fin 4 => (leftRows.getD (k.val + 148) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 148) j.val) (inverse_148 j) (Fin.cases (motive := fun k : Fin 3 => (leftRows.getD (k.val + 149) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 149) j.val) (inverse_149 j) (Fin.cases (motive := fun k : Fin 2 => (leftRows.getD (k.val + 150) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 150) j.val) (inverse_150 j) (Fin.cases (motive := fun k : Fin 1 => (leftRows.getD (k.val + 151) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 151) j.val) (inverse_151 j) (fun z : Fin 0 => Fin.elim0 z))))))))) index

end Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.PackedCompatibility
