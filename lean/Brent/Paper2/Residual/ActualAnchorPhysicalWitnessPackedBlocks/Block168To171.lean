import Brent.Paper2.Residual.ActualAnchorPhysicalWitness
import Brent.Paper2.Residual.ActualAnchorNaturalMinorProduct

/-! Exact compatibility of witness columns and inverse rows 168 through 171.
Closed checks select each named array once before enumerating its entries. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.PackedCompatibility

open Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem minor_168 : ∀ i : Fin 172,
    minorCol168.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 168 := by
  decide +kernel

private theorem inverse_168 : ∀ j : Fin 172,
    leftRow168.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 168 j.val := by
  decide +kernel

private theorem minor_169 : ∀ i : Fin 172,
    minorCol169.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 169 := by
  decide +kernel

private theorem inverse_169 : ∀ j : Fin 172,
    leftRow169.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 169 j.val := by
  decide +kernel

private theorem minor_170 : ∀ i : Fin 172,
    minorCol170.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 170 := by
  decide +kernel

private theorem inverse_170 : ∀ j : Fin 172,
    leftRow170.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 170 j.val := by
  decide +kernel

private theorem minor_171 : ∀ i : Fin 172,
    minorCol171.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 171 := by
  decide +kernel

private theorem inverse_171 : ∀ j : Fin 172,
    leftRow171.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 171 j.val := by
  decide +kernel

theorem minor_columns_168_171 (index : Fin 4) : ∀ i : Fin 172,
    (minorCols.getD (index.val + 168) #[]).getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (index.val + 168) := by
  intro i
  exact (Fin.cases (motive := fun k : Fin 4 => (minorCols.getD (k.val + 168) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 168)) (minor_168 i) (Fin.cases (motive := fun k : Fin 3 => (minorCols.getD (k.val + 169) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 169)) (minor_169 i) (Fin.cases (motive := fun k : Fin 2 => (minorCols.getD (k.val + 170) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 170)) (minor_170 i) (Fin.cases (motive := fun k : Fin 1 => (minorCols.getD (k.val + 171) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 171)) (minor_171 i) (fun z : Fin 0 => Fin.elim0 z))))) index

theorem inverse_rows_168_171 (index : Fin 4) : ∀ j : Fin 172,
    (leftRows.getD (index.val + 168) #[]).getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows (index.val + 168) j.val := by
  intro j
  exact (Fin.cases (motive := fun k : Fin 4 => (leftRows.getD (k.val + 168) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 168) j.val) (inverse_168 j) (Fin.cases (motive := fun k : Fin 3 => (leftRows.getD (k.val + 169) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 169) j.val) (inverse_169 j) (Fin.cases (motive := fun k : Fin 2 => (leftRows.getD (k.val + 170) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 170) j.val) (inverse_170 j) (Fin.cases (motive := fun k : Fin 1 => (leftRows.getD (k.val + 171) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 171) j.val) (inverse_171 j) (fun z : Fin 0 => Fin.elim0 z))))) index

end Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.PackedCompatibility
