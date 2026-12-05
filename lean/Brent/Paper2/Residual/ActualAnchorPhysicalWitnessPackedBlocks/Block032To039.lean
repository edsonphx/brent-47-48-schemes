import Brent.Paper2.Residual.ActualAnchorPhysicalWitness
import Brent.Paper2.Residual.ActualAnchorNaturalMinorProduct

/-! Exact compatibility of witness columns and inverse rows 32 through 39.
Closed checks select each named array once before enumerating its entries. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.PackedCompatibility

open Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem minor_32 : ∀ i : Fin 172,
    minorCol32.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 32 := by
  decide +kernel

private theorem inverse_32 : ∀ j : Fin 172,
    leftRow32.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 32 j.val := by
  decide +kernel

private theorem minor_33 : ∀ i : Fin 172,
    minorCol33.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 33 := by
  decide +kernel

private theorem inverse_33 : ∀ j : Fin 172,
    leftRow33.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 33 j.val := by
  decide +kernel

private theorem minor_34 : ∀ i : Fin 172,
    minorCol34.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 34 := by
  decide +kernel

private theorem inverse_34 : ∀ j : Fin 172,
    leftRow34.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 34 j.val := by
  decide +kernel

private theorem minor_35 : ∀ i : Fin 172,
    minorCol35.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 35 := by
  decide +kernel

private theorem inverse_35 : ∀ j : Fin 172,
    leftRow35.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 35 j.val := by
  decide +kernel

private theorem minor_36 : ∀ i : Fin 172,
    minorCol36.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 36 := by
  decide +kernel

private theorem inverse_36 : ∀ j : Fin 172,
    leftRow36.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 36 j.val := by
  decide +kernel

private theorem minor_37 : ∀ i : Fin 172,
    minorCol37.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 37 := by
  decide +kernel

private theorem inverse_37 : ∀ j : Fin 172,
    leftRow37.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 37 j.val := by
  decide +kernel

private theorem minor_38 : ∀ i : Fin 172,
    minorCol38.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 38 := by
  decide +kernel

private theorem inverse_38 : ∀ j : Fin 172,
    leftRow38.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 38 j.val := by
  decide +kernel

private theorem minor_39 : ∀ i : Fin 172,
    minorCol39.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 39 := by
  decide +kernel

private theorem inverse_39 : ∀ j : Fin 172,
    leftRow39.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 39 j.val := by
  decide +kernel

theorem minor_columns_32_39 (index : Fin 8) : ∀ i : Fin 172,
    (minorCols.getD (index.val + 32) #[]).getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (index.val + 32) := by
  intro i
  exact (Fin.cases (motive := fun k : Fin 8 => (minorCols.getD (k.val + 32) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 32)) (minor_32 i) (Fin.cases (motive := fun k : Fin 7 => (minorCols.getD (k.val + 33) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 33)) (minor_33 i) (Fin.cases (motive := fun k : Fin 6 => (minorCols.getD (k.val + 34) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 34)) (minor_34 i) (Fin.cases (motive := fun k : Fin 5 => (minorCols.getD (k.val + 35) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 35)) (minor_35 i) (Fin.cases (motive := fun k : Fin 4 => (minorCols.getD (k.val + 36) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 36)) (minor_36 i) (Fin.cases (motive := fun k : Fin 3 => (minorCols.getD (k.val + 37) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 37)) (minor_37 i) (Fin.cases (motive := fun k : Fin 2 => (minorCols.getD (k.val + 38) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 38)) (minor_38 i) (Fin.cases (motive := fun k : Fin 1 => (minorCols.getD (k.val + 39) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 39)) (minor_39 i) (fun z : Fin 0 => Fin.elim0 z))))))))) index

theorem inverse_rows_32_39 (index : Fin 8) : ∀ j : Fin 172,
    (leftRows.getD (index.val + 32) #[]).getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows (index.val + 32) j.val := by
  intro j
  exact (Fin.cases (motive := fun k : Fin 8 => (leftRows.getD (k.val + 32) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 32) j.val) (inverse_32 j) (Fin.cases (motive := fun k : Fin 7 => (leftRows.getD (k.val + 33) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 33) j.val) (inverse_33 j) (Fin.cases (motive := fun k : Fin 6 => (leftRows.getD (k.val + 34) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 34) j.val) (inverse_34 j) (Fin.cases (motive := fun k : Fin 5 => (leftRows.getD (k.val + 35) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 35) j.val) (inverse_35 j) (Fin.cases (motive := fun k : Fin 4 => (leftRows.getD (k.val + 36) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 36) j.val) (inverse_36 j) (Fin.cases (motive := fun k : Fin 3 => (leftRows.getD (k.val + 37) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 37) j.val) (inverse_37 j) (Fin.cases (motive := fun k : Fin 2 => (leftRows.getD (k.val + 38) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 38) j.val) (inverse_38 j) (Fin.cases (motive := fun k : Fin 1 => (leftRows.getD (k.val + 39) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 39) j.val) (inverse_39 j) (fun z : Fin 0 => Fin.elim0 z))))))))) index

end Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.PackedCompatibility
