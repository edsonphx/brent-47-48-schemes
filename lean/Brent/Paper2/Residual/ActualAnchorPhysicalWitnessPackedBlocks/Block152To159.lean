import Brent.Paper2.Residual.ActualAnchorPhysicalWitness
import Brent.Paper2.Residual.ActualAnchorNaturalMinorProduct

/-! Exact compatibility of witness columns and inverse rows 152 through 159.
Closed checks select each named array once before enumerating its entries. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.PackedCompatibility

open Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem minor_152 : ∀ i : Fin 172,
    minorCol152.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 152 := by
  decide +kernel

private theorem inverse_152 : ∀ j : Fin 172,
    leftRow152.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 152 j.val := by
  decide +kernel

private theorem minor_153 : ∀ i : Fin 172,
    minorCol153.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 153 := by
  decide +kernel

private theorem inverse_153 : ∀ j : Fin 172,
    leftRow153.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 153 j.val := by
  decide +kernel

private theorem minor_154 : ∀ i : Fin 172,
    minorCol154.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 154 := by
  decide +kernel

private theorem inverse_154 : ∀ j : Fin 172,
    leftRow154.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 154 j.val := by
  decide +kernel

private theorem minor_155 : ∀ i : Fin 172,
    minorCol155.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 155 := by
  decide +kernel

private theorem inverse_155 : ∀ j : Fin 172,
    leftRow155.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 155 j.val := by
  decide +kernel

private theorem minor_156 : ∀ i : Fin 172,
    minorCol156.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 156 := by
  decide +kernel

private theorem inverse_156 : ∀ j : Fin 172,
    leftRow156.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 156 j.val := by
  decide +kernel

private theorem minor_157 : ∀ i : Fin 172,
    minorCol157.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 157 := by
  decide +kernel

private theorem inverse_157 : ∀ j : Fin 172,
    leftRow157.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 157 j.val := by
  decide +kernel

private theorem minor_158 : ∀ i : Fin 172,
    minorCol158.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 158 := by
  decide +kernel

private theorem inverse_158 : ∀ j : Fin 172,
    leftRow158.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 158 j.val := by
  decide +kernel

private theorem minor_159 : ∀ i : Fin 172,
    minorCol159.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 159 := by
  decide +kernel

private theorem inverse_159 : ∀ j : Fin 172,
    leftRow159.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 159 j.val := by
  decide +kernel

theorem minor_columns_152_159 (index : Fin 8) : ∀ i : Fin 172,
    (minorCols.getD (index.val + 152) #[]).getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (index.val + 152) := by
  intro i
  exact (Fin.cases (motive := fun k : Fin 8 => (minorCols.getD (k.val + 152) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 152)) (minor_152 i) (Fin.cases (motive := fun k : Fin 7 => (minorCols.getD (k.val + 153) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 153)) (minor_153 i) (Fin.cases (motive := fun k : Fin 6 => (minorCols.getD (k.val + 154) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 154)) (minor_154 i) (Fin.cases (motive := fun k : Fin 5 => (minorCols.getD (k.val + 155) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 155)) (minor_155 i) (Fin.cases (motive := fun k : Fin 4 => (minorCols.getD (k.val + 156) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 156)) (minor_156 i) (Fin.cases (motive := fun k : Fin 3 => (minorCols.getD (k.val + 157) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 157)) (minor_157 i) (Fin.cases (motive := fun k : Fin 2 => (minorCols.getD (k.val + 158) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 158)) (minor_158 i) (Fin.cases (motive := fun k : Fin 1 => (minorCols.getD (k.val + 159) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 159)) (minor_159 i) (fun z : Fin 0 => Fin.elim0 z))))))))) index

theorem inverse_rows_152_159 (index : Fin 8) : ∀ j : Fin 172,
    (leftRows.getD (index.val + 152) #[]).getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows (index.val + 152) j.val := by
  intro j
  exact (Fin.cases (motive := fun k : Fin 8 => (leftRows.getD (k.val + 152) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 152) j.val) (inverse_152 j) (Fin.cases (motive := fun k : Fin 7 => (leftRows.getD (k.val + 153) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 153) j.val) (inverse_153 j) (Fin.cases (motive := fun k : Fin 6 => (leftRows.getD (k.val + 154) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 154) j.val) (inverse_154 j) (Fin.cases (motive := fun k : Fin 5 => (leftRows.getD (k.val + 155) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 155) j.val) (inverse_155 j) (Fin.cases (motive := fun k : Fin 4 => (leftRows.getD (k.val + 156) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 156) j.val) (inverse_156 j) (Fin.cases (motive := fun k : Fin 3 => (leftRows.getD (k.val + 157) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 157) j.val) (inverse_157 j) (Fin.cases (motive := fun k : Fin 2 => (leftRows.getD (k.val + 158) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 158) j.val) (inverse_158 j) (Fin.cases (motive := fun k : Fin 1 => (leftRows.getD (k.val + 159) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 159) j.val) (inverse_159 j) (fun z : Fin 0 => Fin.elim0 z))))))))) index

end Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.PackedCompatibility
