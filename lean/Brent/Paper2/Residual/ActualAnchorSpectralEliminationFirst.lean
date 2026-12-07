import Brent.Paper2.Residual.ActualAnchorSpectralEliminationRowFirst
import Brent.Paper2.Residual.ActualAnchorSpectralNormalizedRowFirst
import Brent.Paper2.Residual.ActualAnchorSpectralStageShape
import Mathlib.Tactic.FinCases

/-! A complete first transition of the original forty-six-row Gaussian
elimination, assembled from independent kernel-checked row equations. -/
namespace Brent.Paper2.Residual.ActualAnchorSpectralElimination
open GaussianEliminationStages
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
local instance : Fact (Nat.Prime 3943) := ⟨by norm_num⟩

private theorem first_row_0 :
    rowResultWithPivot 46 0 0 (rowsOfPacked firstState0Rows) firstPivot 0 =
      (rowsOfPacked firstState1Rows)[0]! := by decide +kernel

private theorem first_row_2 :
    rowResultWithPivot 46 0 0 (rowsOfPacked firstState0Rows) firstPivot 2 =
      (rowsOfPacked firstState1Rows)[2]! := by decide +kernel

private theorem first_row_3 :
    rowResultWithPivot 46 0 0 (rowsOfPacked firstState0Rows) firstPivot 3 =
      (rowsOfPacked firstState1Rows)[3]! := by decide +kernel

private theorem first_row_4 :
    rowResultWithPivot 46 0 0 (rowsOfPacked firstState0Rows) firstPivot 4 =
      (rowsOfPacked firstState1Rows)[4]! := by decide +kernel

private theorem first_row_5 :
    rowResultWithPivot 46 0 0 (rowsOfPacked firstState0Rows) firstPivot 5 =
      (rowsOfPacked firstState1Rows)[5]! := by decide +kernel

private theorem first_row_6 :
    rowResultWithPivot 46 0 0 (rowsOfPacked firstState0Rows) firstPivot 6 =
      (rowsOfPacked firstState1Rows)[6]! := by decide +kernel

private theorem first_row_7 :
    rowResultWithPivot 46 0 0 (rowsOfPacked firstState0Rows) firstPivot 7 =
      (rowsOfPacked firstState1Rows)[7]! := by decide +kernel

private theorem first_row_8 :
    rowResultWithPivot 46 0 0 (rowsOfPacked firstState0Rows) firstPivot 8 =
      (rowsOfPacked firstState1Rows)[8]! := by decide +kernel

private theorem first_row_9 :
    rowResultWithPivot 46 0 0 (rowsOfPacked firstState0Rows) firstPivot 9 =
      (rowsOfPacked firstState1Rows)[9]! := by decide +kernel

private theorem first_row_10 :
    rowResultWithPivot 46 0 0 (rowsOfPacked firstState0Rows) firstPivot 10 =
      (rowsOfPacked firstState1Rows)[10]! := by decide +kernel

private theorem first_row_11 :
    rowResultWithPivot 46 0 0 (rowsOfPacked firstState0Rows) firstPivot 11 =
      (rowsOfPacked firstState1Rows)[11]! := by decide +kernel

private theorem first_row_12 :
    rowResultWithPivot 46 0 0 (rowsOfPacked firstState0Rows) firstPivot 12 =
      (rowsOfPacked firstState1Rows)[12]! := by decide +kernel

private theorem first_row_13 :
    rowResultWithPivot 46 0 0 (rowsOfPacked firstState0Rows) firstPivot 13 =
      (rowsOfPacked firstState1Rows)[13]! := by decide +kernel

private theorem first_row_14 :
    rowResultWithPivot 46 0 0 (rowsOfPacked firstState0Rows) firstPivot 14 =
      (rowsOfPacked firstState1Rows)[14]! := by decide +kernel

private theorem first_row_15 :
    rowResultWithPivot 46 0 0 (rowsOfPacked firstState0Rows) firstPivot 15 =
      (rowsOfPacked firstState1Rows)[15]! := by decide +kernel

private theorem first_row_16 :
    rowResultWithPivot 46 0 0 (rowsOfPacked firstState0Rows) firstPivot 16 =
      (rowsOfPacked firstState1Rows)[16]! := by decide +kernel

private theorem first_row_17 :
    rowResultWithPivot 46 0 0 (rowsOfPacked firstState0Rows) firstPivot 17 =
      (rowsOfPacked firstState1Rows)[17]! := by decide +kernel

private theorem first_row_18 :
    rowResultWithPivot 46 0 0 (rowsOfPacked firstState0Rows) firstPivot 18 =
      (rowsOfPacked firstState1Rows)[18]! := by decide +kernel

private theorem first_row_19 :
    rowResultWithPivot 46 0 0 (rowsOfPacked firstState0Rows) firstPivot 19 =
      (rowsOfPacked firstState1Rows)[19]! := by decide +kernel

private theorem first_row_20 :
    rowResultWithPivot 46 0 0 (rowsOfPacked firstState0Rows) firstPivot 20 =
      (rowsOfPacked firstState1Rows)[20]! := by decide +kernel

private theorem first_row_21 :
    rowResultWithPivot 46 0 0 (rowsOfPacked firstState0Rows) firstPivot 21 =
      (rowsOfPacked firstState1Rows)[21]! := by decide +kernel

private theorem first_row_22 :
    rowResultWithPivot 46 0 0 (rowsOfPacked firstState0Rows) firstPivot 22 =
      (rowsOfPacked firstState1Rows)[22]! := by decide +kernel

private theorem first_row_23 :
    rowResultWithPivot 46 0 0 (rowsOfPacked firstState0Rows) firstPivot 23 =
      (rowsOfPacked firstState1Rows)[23]! := by decide +kernel

private theorem first_row_24 :
    rowResultWithPivot 46 0 0 (rowsOfPacked firstState0Rows) firstPivot 24 =
      (rowsOfPacked firstState1Rows)[24]! := by decide +kernel

private theorem first_row_25 :
    rowResultWithPivot 46 0 0 (rowsOfPacked firstState0Rows) firstPivot 25 =
      (rowsOfPacked firstState1Rows)[25]! := by decide +kernel

private theorem first_row_26 :
    rowResultWithPivot 46 0 0 (rowsOfPacked firstState0Rows) firstPivot 26 =
      (rowsOfPacked firstState1Rows)[26]! := by decide +kernel

private theorem first_row_27 :
    rowResultWithPivot 46 0 0 (rowsOfPacked firstState0Rows) firstPivot 27 =
      (rowsOfPacked firstState1Rows)[27]! := by decide +kernel

private theorem first_row_28 :
    rowResultWithPivot 46 0 0 (rowsOfPacked firstState0Rows) firstPivot 28 =
      (rowsOfPacked firstState1Rows)[28]! := by decide +kernel

private theorem first_row_29 :
    rowResultWithPivot 46 0 0 (rowsOfPacked firstState0Rows) firstPivot 29 =
      (rowsOfPacked firstState1Rows)[29]! := by decide +kernel

private theorem first_row_30 :
    rowResultWithPivot 46 0 0 (rowsOfPacked firstState0Rows) firstPivot 30 =
      (rowsOfPacked firstState1Rows)[30]! := by decide +kernel

private theorem first_row_31 :
    rowResultWithPivot 46 0 0 (rowsOfPacked firstState0Rows) firstPivot 31 =
      (rowsOfPacked firstState1Rows)[31]! := by decide +kernel

private theorem first_row_32 :
    rowResultWithPivot 46 0 0 (rowsOfPacked firstState0Rows) firstPivot 32 =
      (rowsOfPacked firstState1Rows)[32]! := by decide +kernel

private theorem first_row_33 :
    rowResultWithPivot 46 0 0 (rowsOfPacked firstState0Rows) firstPivot 33 =
      (rowsOfPacked firstState1Rows)[33]! := by decide +kernel

private theorem first_row_34 :
    rowResultWithPivot 46 0 0 (rowsOfPacked firstState0Rows) firstPivot 34 =
      (rowsOfPacked firstState1Rows)[34]! := by decide +kernel

private theorem first_row_35 :
    rowResultWithPivot 46 0 0 (rowsOfPacked firstState0Rows) firstPivot 35 =
      (rowsOfPacked firstState1Rows)[35]! := by decide +kernel

private theorem first_row_36 :
    rowResultWithPivot 46 0 0 (rowsOfPacked firstState0Rows) firstPivot 36 =
      (rowsOfPacked firstState1Rows)[36]! := by decide +kernel

private theorem first_row_37 :
    rowResultWithPivot 46 0 0 (rowsOfPacked firstState0Rows) firstPivot 37 =
      (rowsOfPacked firstState1Rows)[37]! := by decide +kernel

private theorem first_row_38 :
    rowResultWithPivot 46 0 0 (rowsOfPacked firstState0Rows) firstPivot 38 =
      (rowsOfPacked firstState1Rows)[38]! := by decide +kernel

private theorem first_row_39 :
    rowResultWithPivot 46 0 0 (rowsOfPacked firstState0Rows) firstPivot 39 =
      (rowsOfPacked firstState1Rows)[39]! := by decide +kernel

private theorem first_row_40 :
    rowResultWithPivot 46 0 0 (rowsOfPacked firstState0Rows) firstPivot 40 =
      (rowsOfPacked firstState1Rows)[40]! := by decide +kernel

private theorem first_row_41 :
    rowResultWithPivot 46 0 0 (rowsOfPacked firstState0Rows) firstPivot 41 =
      (rowsOfPacked firstState1Rows)[41]! := by decide +kernel

private theorem first_row_42 :
    rowResultWithPivot 46 0 0 (rowsOfPacked firstState0Rows) firstPivot 42 =
      (rowsOfPacked firstState1Rows)[42]! := by decide +kernel

private theorem first_row_43 :
    rowResultWithPivot 46 0 0 (rowsOfPacked firstState0Rows) firstPivot 43 =
      (rowsOfPacked firstState1Rows)[43]! := by decide +kernel

private theorem first_row_44 :
    rowResultWithPivot 46 0 0 (rowsOfPacked firstState0Rows) firstPivot 44 =
      (rowsOfPacked firstState1Rows)[44]! := by decide +kernel

private theorem first_row_45 :
    rowResultWithPivot 46 0 0 (rowsOfPacked firstState0Rows) firstPivot 45 =
      (rowsOfPacked firstState1Rows)[45]! := by decide +kernel

theorem first_rows (i : Fin 46) :
    rowResultWithPivot 46 0 0 (rowsOfPacked firstState0Rows) firstPivot i.val =
      (rowsOfPacked firstState1Rows)[i.val]! := by
  fin_cases i
  · exact first_row_0
  · exact first_shared_row_one
  · exact first_row_2
  · exact first_row_3
  · exact first_row_4
  · exact first_row_5
  · exact first_row_6
  · exact first_row_7
  · exact first_row_8
  · exact first_row_9
  · exact first_row_10
  · exact first_row_11
  · exact first_row_12
  · exact first_row_13
  · exact first_row_14
  · exact first_row_15
  · exact first_row_16
  · exact first_row_17
  · exact first_row_18
  · exact first_row_19
  · exact first_row_20
  · exact first_row_21
  · exact first_row_22
  · exact first_row_23
  · exact first_row_24
  · exact first_row_25
  · exact first_row_26
  · exact first_row_27
  · exact first_row_28
  · exact first_row_29
  · exact first_row_30
  · exact first_row_31
  · exact first_row_32
  · exact first_row_33
  · exact first_row_34
  · exact first_row_35
  · exact first_row_36
  · exact first_row_37
  · exact first_row_38
  · exact first_row_39
  · exact first_row_40
  · exact first_row_41
  · exact first_row_42
  · exact first_row_43
  · exact first_row_44
  · exact first_row_45

/-- This is the exact original pivot step, not a replacement elimination. -/
theorem first_transition :
    pivotStep 46 0 (rowsOfPacked firstState0Rows) =
      some (rowsOfPacked firstState1Rows) := by
  apply pivotStep_eq_of_normalized_rows 46 0 0 _ _ firstPivot first_pivot_choice
    (rowsOfPacked_size _) (rowsOfPacked_size _) first_pivot_normalization
  intro i hi
  exact first_rows ⟨i, hi⟩

end Brent.Paper2.Residual.ActualAnchorSpectralElimination
