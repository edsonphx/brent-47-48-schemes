import Brent.Paper2.Residual.ActualAnchorSpectralData
import Brent.Paper2.Residual.ActualAnchorSpectralNaturalProduct
import Mathlib.Algebra.BigOperators.Fin

/-! Natural dot products certify the packed inverse products without
repeating the physical Gaussian calculation at each matrix entry. -/
namespace Brent.Paper2.Residual.ActualAnchorSpectralData
open ActualAnchor
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def naturalProduct (g : Fin 9) (i j : Fin 46) : Nat :=
  ∑ k : Fin 46,
    naturalEntry (inverseRows.getD g.val #[]) i.val k.val *
      naturalEntry (pivotRows.getD g.val #[]) k.val j.val

theorem product_eq_cast (g : Fin 9) (i j : Fin 46) :
    (inverse g * pivot g) i j = (naturalProduct g i j : F) := by
  simp only [inverse, pivot, matrixOfRows, Matrix.mul_apply,
    naturalProduct, Nat.cast_sum, Nat.cast_mul]

theorem core_pivot_rows_binding : NaturalProduct.pivotRows = pivotRows := rfl

theorem core_inverse_rows_binding : NaturalProduct.inverseRows = inverseRows := rfl

theorem core_column_binding (g : Fin 9) (k j : Fin 46) :
    NaturalProduct.rightEntry g k j =
      naturalEntry (pivotRows.getD g.val #[]) k.val j.val := by
  rw [← core_pivot_rows_binding]
  change NaturalProduct.rightEntry g k j =
    Brent.Arithmetic.PackedNaturalDot.digit 12
      ((NaturalProduct.pivotRows.getD g.val #[]).getD k.val 0) j.val
  fin_cases g
  · exact NaturalProduct.column_binding_0 k j
  · exact NaturalProduct.column_binding_1 k j
  · exact NaturalProduct.column_binding_2 k j
  · exact NaturalProduct.column_binding_3 k j
  · exact NaturalProduct.column_binding_4 k j
  · exact NaturalProduct.column_binding_5 k j
  · exact NaturalProduct.column_binding_6 k j
  · exact NaturalProduct.column_binding_7 k j
  · exact NaturalProduct.column_binding_8 k j

theorem naturalProduct_eq_core (g : Fin 9) (i j : Fin 46) :
    naturalProduct g i j = NaturalProduct.value g i j := by
  symm
  unfold NaturalProduct.value
  rw [Brent.Arithmetic.PackedNaturalDot.dot_eq_sum_range]
  rw [← List.sum_toFinset _ List.nodup_range]
  rw [List.toFinset_range, Finset.sum_range]
  unfold naturalProduct
  apply Finset.sum_congr rfl
  intro k _
  change Brent.Arithmetic.PackedNaturalDot.digit 12
      ((NaturalProduct.inverseRows.getD g.val #[]).getD i.val 0) k.val *
      NaturalProduct.rightEntry g k j = _
  rw [core_column_binding, core_inverse_rows_binding]
  rfl

private theorem natural_product_0 : ∀ i j : Fin 46,
    naturalProduct 0 i j % 3943 = if i = j then 1 else 0 := by
  intro i j
  rw [naturalProduct_eq_core]
  exact NaturalProduct.product_0 i j

private theorem natural_product_1 : ∀ i j : Fin 46,
    naturalProduct 1 i j % 3943 = if i = j then 1 else 0 := by
  intro i j
  rw [naturalProduct_eq_core]
  exact NaturalProduct.product_1 i j

private theorem natural_product_2 : ∀ i j : Fin 46,
    naturalProduct 2 i j % 3943 = if i = j then 1 else 0 := by
  intro i j
  rw [naturalProduct_eq_core]
  exact NaturalProduct.product_2 i j

private theorem natural_product_3 : ∀ i j : Fin 46,
    naturalProduct 3 i j % 3943 = if i = j then 1 else 0 := by
  intro i j
  rw [naturalProduct_eq_core]
  exact NaturalProduct.product_3 i j

private theorem natural_product_4 : ∀ i j : Fin 46,
    naturalProduct 4 i j % 3943 = if i = j then 1 else 0 := by
  intro i j
  rw [naturalProduct_eq_core]
  exact NaturalProduct.product_4 i j

private theorem natural_product_5 : ∀ i j : Fin 46,
    naturalProduct 5 i j % 3943 = if i = j then 1 else 0 := by
  intro i j
  rw [naturalProduct_eq_core]
  exact NaturalProduct.product_5 i j

private theorem natural_product_6 : ∀ i j : Fin 46,
    naturalProduct 6 i j % 3943 = if i = j then 1 else 0 := by
  intro i j
  rw [naturalProduct_eq_core]
  exact NaturalProduct.product_6 i j

private theorem natural_product_7 : ∀ i j : Fin 46,
    naturalProduct 7 i j % 3943 = if i = j then 1 else 0 := by
  intro i j
  rw [naturalProduct_eq_core]
  exact NaturalProduct.product_7 i j

private theorem natural_product_8 : ∀ i j : Fin 46,
    naturalProduct 8 i j % 3943 = if i = j then 1 else 0 := by
  intro i j
  rw [naturalProduct_eq_core]
  exact NaturalProduct.product_8 i j

theorem natural_product (g : Fin 9) : ∀ i j : Fin 46,
    naturalProduct g i j % 3943 = if i = j then 1 else 0 := by
  fin_cases g
  · exact natural_product_0
  · exact natural_product_1
  · exact natural_product_2
  · exact natural_product_3
  · exact natural_product_4
  · exact natural_product_5
  · exact natural_product_6
  · exact natural_product_7
  · exact natural_product_8

theorem inverse_mul_pivot (g : Fin 9) :
    inverse g * pivot g = 1 := by
  ext i j
  rw [product_eq_cast, ← ZMod.natCast_mod, natural_product]
  split_ifs with h
  · simp [Matrix.one_apply, h]
  · simp [Matrix.one_apply, h]

end Brent.Paper2.Residual.ActualAnchorSpectralData
