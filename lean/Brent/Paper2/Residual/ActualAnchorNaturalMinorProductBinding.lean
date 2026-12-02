import Brent.Paper2.Residual.ActualAnchorNaturalMinorProduct
import Brent.Paper2.Residual.ActualAnchorPackedMinorProduct
import Mathlib.Algebra.BigOperators.Fin

/-! Exact link from core natural arithmetic to the existing packed matrix product.
Both original tables and the original naturalProduct remain unchanged. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate
open scoped BigOperators

theorem natural_minor_rows_binding : NaturalProduct.minorRows = minorRows := rfl

theorem natural_inverse_rows_binding : NaturalProduct.inverseRows = inverseRows := rfl

theorem natural_product_value_eq (i j : Fin 172) :
    NaturalProduct.value i j = naturalProduct i j := by
  unfold NaturalProduct.value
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
