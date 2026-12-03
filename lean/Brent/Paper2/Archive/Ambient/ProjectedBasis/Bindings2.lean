import Brent.Paper2.Archive.Ambient.ProjectedBasis.Values
import Brent.Paper2.Archive.KernelReflexivity
import Mathlib.Tactic.FinCases

namespace Brent.Paper2.Archive.AmbientChart.ProjectedBasis
open SparseRat
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem outer2_00_binding (a : Fin 8) :
    outer 0 2 (pivots 2 a) = outer2_00 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer2_01_binding (a : Fin 8) :
    outer 1 2 (pivots 2 a) = outer2_01 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer2_02_binding (a : Fin 8) :
    outer 2 2 (pivots 2 a) = outer2_02 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer2_03_binding (a : Fin 8) :
    outer 3 2 (pivots 2 a) = outer2_03 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer2_04_binding (a : Fin 8) :
    outer 4 2 (pivots 2 a) = outer2_04 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer2_05_binding (a : Fin 8) :
    outer 5 2 (pivots 2 a) = outer2_05 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer2_06_binding (a : Fin 8) :
    outer 6 2 (pivots 2 a) = outer2_06 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer2_07_binding (a : Fin 8) :
    outer 7 2 (pivots 2 a) = outer2_07 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer2_08_binding (a : Fin 8) :
    outer 8 2 (pivots 2 a) = outer2_08 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer2_09_binding (a : Fin 8) :
    outer 9 2 (pivots 2 a) = outer2_09 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer2_10_binding (a : Fin 8) :
    outer 10 2 (pivots 2 a) = outer2_10 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer2_11_binding (a : Fin 8) :
    outer 11 2 (pivots 2 a) = outer2_11 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer2_12_binding (a : Fin 8) :
    outer 12 2 (pivots 2 a) = outer2_12 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer2_13_binding (a : Fin 8) :
    outer 13 2 (pivots 2 a) = outer2_13 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer2_14_binding (a : Fin 8) :
    outer 14 2 (pivots 2 a) = outer2_14 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer2_15_binding (a : Fin 8) :
    outer 15 2 (pivots 2 a) = outer2_15 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer2_16_binding (a : Fin 8) :
    outer 16 2 (pivots 2 a) = outer2_16 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer2_17_binding (a : Fin 8) :
    outer 17 2 (pivots 2 a) = outer2_17 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer2_18_binding (a : Fin 8) :
    outer 18 2 (pivots 2 a) = outer2_18 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer2_19_binding (a : Fin 8) :
    outer 19 2 (pivots 2 a) = outer2_19 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer2_20_binding (a : Fin 8) :
    outer 20 2 (pivots 2 a) = outer2_20 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer2_21_binding (a : Fin 8) :
    outer 21 2 (pivots 2 a) = outer2_21 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer2_22_binding (a : Fin 8) :
    outer 22 2 (pivots 2 a) = outer2_22 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer2_23_binding (a : Fin 8) :
    outer 23 2 (pivots 2 a) = outer2_23 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer2_24_binding (a : Fin 8) :
    outer 24 2 (pivots 2 a) = outer2_24 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer2_25_binding (a : Fin 8) :
    outer 25 2 (pivots 2 a) = outer2_25 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer2_26_binding (a : Fin 8) :
    outer 26 2 (pivots 2 a) = outer2_26 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer2_27_binding (a : Fin 8) :
    outer 27 2 (pivots 2 a) = outer2_27 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer2_28_binding (a : Fin 8) :
    outer 28 2 (pivots 2 a) = outer2_28 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer2_29_binding (a : Fin 8) :
    outer 29 2 (pivots 2 a) = outer2_29 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer2_30_binding (a : Fin 8) :
    outer 30 2 (pivots 2 a) = outer2_30 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer2_31_binding (a : Fin 8) :
    outer 31 2 (pivots 2 a) = outer2_31 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

theorem outerMode2_binding (q : Fin 32) (a : Fin 8) :
    outer q 2 (pivots 2 a) = outerMode2 q a := by
  fin_cases q
  · exact outer2_00_binding a
  · exact outer2_01_binding a
  · exact outer2_02_binding a
  · exact outer2_03_binding a
  · exact outer2_04_binding a
  · exact outer2_05_binding a
  · exact outer2_06_binding a
  · exact outer2_07_binding a
  · exact outer2_08_binding a
  · exact outer2_09_binding a
  · exact outer2_10_binding a
  · exact outer2_11_binding a
  · exact outer2_12_binding a
  · exact outer2_13_binding a
  · exact outer2_14_binding a
  · exact outer2_15_binding a
  · exact outer2_16_binding a
  · exact outer2_17_binding a
  · exact outer2_18_binding a
  · exact outer2_19_binding a
  · exact outer2_20_binding a
  · exact outer2_21_binding a
  · exact outer2_22_binding a
  · exact outer2_23_binding a
  · exact outer2_24_binding a
  · exact outer2_25_binding a
  · exact outer2_26_binding a
  · exact outer2_27_binding a
  · exact outer2_28_binding a
  · exact outer2_29_binding a
  · exact outer2_30_binding a
  · exact outer2_31_binding a

end Brent.Paper2.Archive.AmbientChart.ProjectedBasis
