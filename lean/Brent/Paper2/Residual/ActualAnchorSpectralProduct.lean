import Brent.Paper2.Residual.ActualAnchorSpectralData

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

private theorem natural_product_0 : ∀ i j : Fin 46,
    naturalProduct 0 i j % 3943 = if i = j then 1 else 0 := by
  decide +kernel

private theorem natural_product_1 : ∀ i j : Fin 46,
    naturalProduct 1 i j % 3943 = if i = j then 1 else 0 := by
  decide +kernel

private theorem natural_product_2 : ∀ i j : Fin 46,
    naturalProduct 2 i j % 3943 = if i = j then 1 else 0 := by
  decide +kernel

private theorem natural_product_3 : ∀ i j : Fin 46,
    naturalProduct 3 i j % 3943 = if i = j then 1 else 0 := by
  decide +kernel

private theorem natural_product_4 : ∀ i j : Fin 46,
    naturalProduct 4 i j % 3943 = if i = j then 1 else 0 := by
  decide +kernel

private theorem natural_product_5 : ∀ i j : Fin 46,
    naturalProduct 5 i j % 3943 = if i = j then 1 else 0 := by
  decide +kernel

private theorem natural_product_6 : ∀ i j : Fin 46,
    naturalProduct 6 i j % 3943 = if i = j then 1 else 0 := by
  decide +kernel

private theorem natural_product_7 : ∀ i j : Fin 46,
    naturalProduct 7 i j % 3943 = if i = j then 1 else 0 := by
  decide +kernel

private theorem natural_product_8 : ∀ i j : Fin 46,
    naturalProduct 8 i j % 3943 = if i = j then 1 else 0 := by
  decide +kernel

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
