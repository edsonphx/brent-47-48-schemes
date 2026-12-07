import Brent.Paper2.Residual.ActualAnchorPhysicalWitness
import Brent.Paper2.Residual.ActualAnchorNaturalMinorProduct

/-! Exact compatibility of witness columns and inverse rows 128 through 135.
Closed checks select each named array once before enumerating its entries. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.PackedCompatibility

open Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem minor_128 : ∀ i : Fin 172,
    minorCol128.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 128 := by
  decide +kernel

private theorem inverse_128 : ∀ j : Fin 172,
    leftRow128.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 128 j.val := by
  decide +kernel

private theorem minor_129 : ∀ i : Fin 172,
    minorCol129.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 129 := by
  decide +kernel

private theorem inverse_129 : ∀ j : Fin 172,
    leftRow129.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 129 j.val := by
  decide +kernel

private theorem minor_130 : ∀ i : Fin 172,
    minorCol130.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 130 := by
  decide +kernel

private theorem inverse_130 : ∀ j : Fin 172,
    leftRow130.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 130 j.val := by
  decide +kernel

private theorem minor_131 : ∀ i : Fin 172,
    minorCol131.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 131 := by
  decide +kernel

private theorem inverse_131 : ∀ j : Fin 172,
    leftRow131.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 131 j.val := by
  decide +kernel

private theorem minor_132 : ∀ i : Fin 172,
    minorCol132.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 132 := by
  decide +kernel

private theorem inverse_132 : ∀ j : Fin 172,
    leftRow132.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 132 j.val := by
  decide +kernel

private theorem minor_133 : ∀ i : Fin 172,
    minorCol133.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 133 := by
  decide +kernel

private theorem inverse_133 : ∀ j : Fin 172,
    leftRow133.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 133 j.val := by
  decide +kernel

private theorem minor_134 : ∀ i : Fin 172,
    minorCol134.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 134 := by
  decide +kernel

private theorem inverse_134 : ∀ j : Fin 172,
    leftRow134.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 134 j.val := by
  decide +kernel

private theorem minor_135 : ∀ i : Fin 172,
    minorCol135.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 135 := by
  decide +kernel

private theorem inverse_135 : ∀ j : Fin 172,
    leftRow135.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 135 j.val := by
  decide +kernel

theorem minor_columns_128_135 (index : Fin 8) : ∀ i : Fin 172,
    (minorCols.getD (index.val + 128) #[]).getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (index.val + 128) := by
  intro i
  exact (Fin.cases (motive := fun k : Fin 8 => (minorCols.getD (k.val + 128) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 128)) (minor_128 i) (Fin.cases (motive := fun k : Fin 7 => (minorCols.getD (k.val + 129) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 129)) (minor_129 i) (Fin.cases (motive := fun k : Fin 6 => (minorCols.getD (k.val + 130) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 130)) (minor_130 i) (Fin.cases (motive := fun k : Fin 5 => (minorCols.getD (k.val + 131) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 131)) (minor_131 i) (Fin.cases (motive := fun k : Fin 4 => (minorCols.getD (k.val + 132) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 132)) (minor_132 i) (Fin.cases (motive := fun k : Fin 3 => (minorCols.getD (k.val + 133) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 133)) (minor_133 i) (Fin.cases (motive := fun k : Fin 2 => (minorCols.getD (k.val + 134) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 134)) (minor_134 i) (Fin.cases (motive := fun k : Fin 1 => (minorCols.getD (k.val + 135) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 135)) (minor_135 i) (fun z : Fin 0 => Fin.elim0 z))))))))) index

theorem inverse_rows_128_135 (index : Fin 8) : ∀ j : Fin 172,
    (leftRows.getD (index.val + 128) #[]).getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows (index.val + 128) j.val := by
  intro j
  exact (Fin.cases (motive := fun k : Fin 8 => (leftRows.getD (k.val + 128) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 128) j.val) (inverse_128 j) (Fin.cases (motive := fun k : Fin 7 => (leftRows.getD (k.val + 129) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 129) j.val) (inverse_129 j) (Fin.cases (motive := fun k : Fin 6 => (leftRows.getD (k.val + 130) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 130) j.val) (inverse_130 j) (Fin.cases (motive := fun k : Fin 5 => (leftRows.getD (k.val + 131) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 131) j.val) (inverse_131 j) (Fin.cases (motive := fun k : Fin 4 => (leftRows.getD (k.val + 132) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 132) j.val) (inverse_132 j) (Fin.cases (motive := fun k : Fin 3 => (leftRows.getD (k.val + 133) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 133) j.val) (inverse_133 j) (Fin.cases (motive := fun k : Fin 2 => (leftRows.getD (k.val + 134) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 134) j.val) (inverse_134 j) (Fin.cases (motive := fun k : Fin 1 => (leftRows.getD (k.val + 135) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 135) j.val) (inverse_135 j) (fun z : Fin 0 => Fin.elim0 z))))))))) index

end Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.PackedCompatibility
