import Brent.Paper2.Residual.ActualAnchorPhysicalWitness
import Brent.Paper2.Residual.ActualAnchorNaturalMinorProduct

/-! Exact compatibility of witness columns and inverse rows 16 through 23.
Closed checks select each named array once before enumerating its entries. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.PackedCompatibility

open Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem minor_16 : ∀ i : Fin 172,
    minorCol16.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 16 := by
  decide +kernel

private theorem inverse_16 : ∀ j : Fin 172,
    leftRow16.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 16 j.val := by
  decide +kernel

private theorem minor_17 : ∀ i : Fin 172,
    minorCol17.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 17 := by
  decide +kernel

private theorem inverse_17 : ∀ j : Fin 172,
    leftRow17.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 17 j.val := by
  decide +kernel

private theorem minor_18 : ∀ i : Fin 172,
    minorCol18.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 18 := by
  decide +kernel

private theorem inverse_18 : ∀ j : Fin 172,
    leftRow18.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 18 j.val := by
  decide +kernel

private theorem minor_19 : ∀ i : Fin 172,
    minorCol19.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 19 := by
  decide +kernel

private theorem inverse_19 : ∀ j : Fin 172,
    leftRow19.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 19 j.val := by
  decide +kernel

private theorem minor_20 : ∀ i : Fin 172,
    minorCol20.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 20 := by
  decide +kernel

private theorem inverse_20 : ∀ j : Fin 172,
    leftRow20.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 20 j.val := by
  decide +kernel

private theorem minor_21 : ∀ i : Fin 172,
    minorCol21.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 21 := by
  decide +kernel

private theorem inverse_21 : ∀ j : Fin 172,
    leftRow21.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 21 j.val := by
  decide +kernel

private theorem minor_22 : ∀ i : Fin 172,
    minorCol22.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 22 := by
  decide +kernel

private theorem inverse_22 : ∀ j : Fin 172,
    leftRow22.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 22 j.val := by
  decide +kernel

private theorem minor_23 : ∀ i : Fin 172,
    minorCol23.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 23 := by
  decide +kernel

private theorem inverse_23 : ∀ j : Fin 172,
    leftRow23.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 23 j.val := by
  decide +kernel

theorem minor_columns_16_23 (index : Fin 8) : ∀ i : Fin 172,
    (minorCols.getD (index.val + 16) #[]).getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (index.val + 16) := by
  intro i
  exact (Fin.cases (motive := fun k : Fin 8 => (minorCols.getD (k.val + 16) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 16)) (minor_16 i) (Fin.cases (motive := fun k : Fin 7 => (minorCols.getD (k.val + 17) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 17)) (minor_17 i) (Fin.cases (motive := fun k : Fin 6 => (minorCols.getD (k.val + 18) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 18)) (minor_18 i) (Fin.cases (motive := fun k : Fin 5 => (minorCols.getD (k.val + 19) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 19)) (minor_19 i) (Fin.cases (motive := fun k : Fin 4 => (minorCols.getD (k.val + 20) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 20)) (minor_20 i) (Fin.cases (motive := fun k : Fin 3 => (minorCols.getD (k.val + 21) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 21)) (minor_21 i) (Fin.cases (motive := fun k : Fin 2 => (minorCols.getD (k.val + 22) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 22)) (minor_22 i) (Fin.cases (motive := fun k : Fin 1 => (minorCols.getD (k.val + 23) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 23)) (minor_23 i) (fun z : Fin 0 => Fin.elim0 z))))))))) index

theorem inverse_rows_16_23 (index : Fin 8) : ∀ j : Fin 172,
    (leftRows.getD (index.val + 16) #[]).getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows (index.val + 16) j.val := by
  intro j
  exact (Fin.cases (motive := fun k : Fin 8 => (leftRows.getD (k.val + 16) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 16) j.val) (inverse_16 j) (Fin.cases (motive := fun k : Fin 7 => (leftRows.getD (k.val + 17) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 17) j.val) (inverse_17 j) (Fin.cases (motive := fun k : Fin 6 => (leftRows.getD (k.val + 18) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 18) j.val) (inverse_18 j) (Fin.cases (motive := fun k : Fin 5 => (leftRows.getD (k.val + 19) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 19) j.val) (inverse_19 j) (Fin.cases (motive := fun k : Fin 4 => (leftRows.getD (k.val + 20) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 20) j.val) (inverse_20 j) (Fin.cases (motive := fun k : Fin 3 => (leftRows.getD (k.val + 21) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 21) j.val) (inverse_21 j) (Fin.cases (motive := fun k : Fin 2 => (leftRows.getD (k.val + 22) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 22) j.val) (inverse_22 j) (Fin.cases (motive := fun k : Fin 1 => (leftRows.getD (k.val + 23) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 23) j.val) (inverse_23 j) (fun z : Fin 0 => Fin.elim0 z))))))))) index

end Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.PackedCompatibility
