import Brent.Paper2.Residual.ActualAnchorNaturalMinorProductBinding
import Brent.Paper2.Residual.ActualAnchorNaturalMinorRows.Rows001To008
import Mathlib.Tactic.FinCases

/-! Bounded kernel replay for physical minor product rows 1 through 8.
The packed tables and naturalProduct are imported unchanged. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem natural_row_1 : ∀ j : Fin 172,
    naturalProduct 1 j % 3943 = if (1 : Fin 172) = j then 1 else 0 := by
  exact natural_row_of_core (1 : Fin 172)
    (NaturalProduct.rows_1_8 (0 : Fin 8))

private theorem natural_row_2 : ∀ j : Fin 172,
    naturalProduct 2 j % 3943 = if (2 : Fin 172) = j then 1 else 0 := by
  exact natural_row_of_core (2 : Fin 172)
    (NaturalProduct.rows_1_8 (1 : Fin 8))

private theorem natural_row_3 : ∀ j : Fin 172,
    naturalProduct 3 j % 3943 = if (3 : Fin 172) = j then 1 else 0 := by
  exact natural_row_of_core (3 : Fin 172)
    (NaturalProduct.rows_1_8 (2 : Fin 8))

private theorem natural_row_4 : ∀ j : Fin 172,
    naturalProduct 4 j % 3943 = if (4 : Fin 172) = j then 1 else 0 := by
  exact natural_row_of_core (4 : Fin 172)
    (NaturalProduct.rows_1_8 (3 : Fin 8))

private theorem natural_row_5 : ∀ j : Fin 172,
    naturalProduct 5 j % 3943 = if (5 : Fin 172) = j then 1 else 0 := by
  exact natural_row_of_core (5 : Fin 172)
    (NaturalProduct.rows_1_8 (4 : Fin 8))

private theorem natural_row_6 : ∀ j : Fin 172,
    naturalProduct 6 j % 3943 = if (6 : Fin 172) = j then 1 else 0 := by
  exact natural_row_of_core (6 : Fin 172)
    (NaturalProduct.rows_1_8 (5 : Fin 8))

private theorem natural_row_7 : ∀ j : Fin 172,
    naturalProduct 7 j % 3943 = if (7 : Fin 172) = j then 1 else 0 := by
  exact natural_row_of_core (7 : Fin 172)
    (NaturalProduct.rows_1_8 (6 : Fin 8))

private theorem natural_row_8 : ∀ j : Fin 172,
    naturalProduct 8 j % 3943 = if (8 : Fin 172) = j then 1 else 0 := by
  exact natural_row_of_core (8 : Fin 172)
    (NaturalProduct.rows_1_8 (7 : Fin 8))

/-- Public block interface; all individual row proofs remain private. -/
theorem natural_rows_1_8 (i : Fin 8) : ∀ j : Fin 172,
    naturalProduct (Fin.ofNat 172 (i.val + 1)) j % 3943 =
      if (Fin.ofNat 172 (i.val + 1)) = j then 1 else 0 := by
  fin_cases i
  · exact natural_row_1
  · exact natural_row_2
  · exact natural_row_3
  · exact natural_row_4
  · exact natural_row_5
  · exact natural_row_6
  · exact natural_row_7
  · exact natural_row_8

end Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate
