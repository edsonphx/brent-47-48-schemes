import Brent.Paper2.Residual.ActualAnchorNaturalMinorProduct
import Brent.Paper2.Residual.ActualAnchorPhysicalMinorSparseColumns
import Brent.Paper2.Residual.ActualAnchorPackedMinorProduct
import Mathlib.Algebra.BigOperators.Fin

/-! Exact link from core natural arithmetic to the existing packed matrix product.
Both original tables and the original naturalProduct remain unchanged. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate
open scoped BigOperators

theorem natural_minor_rows_binding : NaturalProduct.minorRows = minorRows := rfl

theorem natural_inverse_rows_binding : NaturalProduct.inverseRows = inverseRows := rfl

/-- Sparse evaluation of the original core natural product. -/
def sparseNaturalValue (i j : Fin 172) : Nat :=
  ((SparseColumns.columns.getD j.val []).map fun p =>
    NaturalProduct.naturalEntry NaturalProduct.inverseRows i.val p.1 * p.2).sum

theorem sparse_natural_value_eq (i j : Fin 172) :
    sparseNaturalValue i j = NaturalProduct.value i j := by
  change NaturalProduct.sparseValue i j = NaturalProduct.value i j
  rw [NaturalProduct.value_eq_dense]
  exact NaturalProduct.sparse_value_eq_dense i j

theorem natural_product_value_eq (i j : Fin 172) :
    NaturalProduct.value i j = naturalProduct i j := by
  rw [NaturalProduct.value_eq_dense]
  unfold NaturalProduct.denseValue
  rw [natural_minor_rows_binding, natural_inverse_rows_binding]
  change ((List.range 172).map fun k =>
      naturalEntry inverseRows i.val k * naturalEntry minorRows k j.val).sum = _
  have hrange : (List.range 172).Nodup := List.nodup_range
  rw [← List.sum_toFinset _ hrange]
  rw [List.toFinset_range, Finset.sum_range]
  rfl

theorem natural_row_of_core (i : Fin 172)
    (h : ∀ j : Fin 172, NaturalProduct.value i j % 3943 = if i = j then 1 else 0) :
    ∀ j : Fin 172, naturalProduct i j % 3943 = if i = j then 1 else 0 := by
  intro j
  rw [← natural_product_value_eq]
  exact h j

end Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate
