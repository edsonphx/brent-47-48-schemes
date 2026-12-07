import Brent.Paper2.Residual.ActualAnchorPhysicalWitness
import Brent.Paper2.Residual.ActualAnchorNaturalMinorProduct

/-! Exact compatibility of witness columns and inverse rows 112 through 119.
Closed checks select each named array once before enumerating its entries. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.PackedCompatibility

open Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem minor_112 : ∀ i : Fin 172,
    minorCol112.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 112 := by
  decide +kernel

private theorem inverse_112 : ∀ j : Fin 172,
    leftRow112.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 112 j.val := by
  decide +kernel

private theorem minor_113 : ∀ i : Fin 172,
    minorCol113.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 113 := by
  decide +kernel

private theorem inverse_113 : ∀ j : Fin 172,
    leftRow113.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 113 j.val := by
  decide +kernel

private theorem minor_114 : ∀ i : Fin 172,
    minorCol114.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 114 := by
  decide +kernel

private theorem inverse_114 : ∀ j : Fin 172,
    leftRow114.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 114 j.val := by
  decide +kernel

private theorem minor_115 : ∀ i : Fin 172,
    minorCol115.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 115 := by
  decide +kernel

private theorem inverse_115 : ∀ j : Fin 172,
    leftRow115.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 115 j.val := by
  decide +kernel

private theorem minor_116 : ∀ i : Fin 172,
    minorCol116.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 116 := by
  decide +kernel

private theorem inverse_116 : ∀ j : Fin 172,
    leftRow116.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 116 j.val := by
  decide +kernel

private theorem minor_117 : ∀ i : Fin 172,
    minorCol117.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 117 := by
  decide +kernel

private theorem inverse_117 : ∀ j : Fin 172,
    leftRow117.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 117 j.val := by
  decide +kernel

private theorem minor_118 : ∀ i : Fin 172,
    minorCol118.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 118 := by
  decide +kernel

private theorem inverse_118 : ∀ j : Fin 172,
    leftRow118.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 118 j.val := by
  decide +kernel

private theorem minor_119 : ∀ i : Fin 172,
    minorCol119.getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val 119 := by
  decide +kernel

private theorem inverse_119 : ∀ j : Fin 172,
    leftRow119.getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows 119 j.val := by
  decide +kernel

theorem minor_columns_112_119 (index : Fin 8) : ∀ i : Fin 172,
    (minorCols.getD (index.val + 112) #[]).getD i.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (index.val + 112) := by
  intro i
  exact (Fin.cases (motive := fun k : Fin 8 => (minorCols.getD (k.val + 112) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 112)) (minor_112 i) (Fin.cases (motive := fun k : Fin 7 => (minorCols.getD (k.val + 113) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 113)) (minor_113 i) (Fin.cases (motive := fun k : Fin 6 => (minorCols.getD (k.val + 114) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 114)) (minor_114 i) (Fin.cases (motive := fun k : Fin 5 => (minorCols.getD (k.val + 115) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 115)) (minor_115 i) (Fin.cases (motive := fun k : Fin 4 => (minorCols.getD (k.val + 116) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 116)) (minor_116 i) (Fin.cases (motive := fun k : Fin 3 => (minorCols.getD (k.val + 117) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 117)) (minor_117 i) (Fin.cases (motive := fun k : Fin 2 => (minorCols.getD (k.val + 118) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 118)) (minor_118 i) (Fin.cases (motive := fun k : Fin 1 => (minorCols.getD (k.val + 119) #[]).getD i.val 0 = NaturalProduct.naturalEntry NaturalProduct.minorRows i.val (k.val + 119)) (minor_119 i) (fun z : Fin 0 => Fin.elim0 z))))))))) index

theorem inverse_rows_112_119 (index : Fin 8) : ∀ j : Fin 172,
    (leftRows.getD (index.val + 112) #[]).getD j.val 0 =
      NaturalProduct.naturalEntry NaturalProduct.inverseRows (index.val + 112) j.val := by
  intro j
  exact (Fin.cases (motive := fun k : Fin 8 => (leftRows.getD (k.val + 112) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 112) j.val) (inverse_112 j) (Fin.cases (motive := fun k : Fin 7 => (leftRows.getD (k.val + 113) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 113) j.val) (inverse_113 j) (Fin.cases (motive := fun k : Fin 6 => (leftRows.getD (k.val + 114) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 114) j.val) (inverse_114 j) (Fin.cases (motive := fun k : Fin 5 => (leftRows.getD (k.val + 115) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 115) j.val) (inverse_115 j) (Fin.cases (motive := fun k : Fin 4 => (leftRows.getD (k.val + 116) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 116) j.val) (inverse_116 j) (Fin.cases (motive := fun k : Fin 3 => (leftRows.getD (k.val + 117) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 117) j.val) (inverse_117 j) (Fin.cases (motive := fun k : Fin 2 => (leftRows.getD (k.val + 118) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 118) j.val) (inverse_118 j) (Fin.cases (motive := fun k : Fin 1 => (leftRows.getD (k.val + 119) #[]).getD j.val 0 = NaturalProduct.naturalEntry NaturalProduct.inverseRows (k.val + 119) j.val) (inverse_119 j) (fun z : Fin 0 => Fin.elim0 z))))))))) index

end Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.PackedCompatibility
