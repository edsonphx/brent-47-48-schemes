import Brent.Paper2.Archive.Ambient.ProjectedBasis.Values
import Brent.Paper2.Archive.KernelReflexivity
import Mathlib.Tactic.FinCases

namespace Brent.Paper2.Archive.AmbientChart.ProjectedBasis
open SparseRat
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem outer1_00_binding (a : Fin 8) :
    outer 0 1 (pivots 1 a) = outer1_00 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer1_01_binding (a : Fin 8) :
    outer 1 1 (pivots 1 a) = outer1_01 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer1_02_binding (a : Fin 8) :
    outer 2 1 (pivots 1 a) = outer1_02 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer1_03_binding (a : Fin 8) :
    outer 3 1 (pivots 1 a) = outer1_03 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer1_04_binding (a : Fin 8) :
    outer 4 1 (pivots 1 a) = outer1_04 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer1_05_binding (a : Fin 8) :
    outer 5 1 (pivots 1 a) = outer1_05 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer1_06_binding (a : Fin 8) :
    outer 6 1 (pivots 1 a) = outer1_06 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer1_07_binding (a : Fin 8) :
    outer 7 1 (pivots 1 a) = outer1_07 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer1_08_binding (a : Fin 8) :
    outer 8 1 (pivots 1 a) = outer1_08 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer1_09_binding (a : Fin 8) :
    outer 9 1 (pivots 1 a) = outer1_09 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer1_10_binding (a : Fin 8) :
    outer 10 1 (pivots 1 a) = outer1_10 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer1_11_binding (a : Fin 8) :
    outer 11 1 (pivots 1 a) = outer1_11 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer1_12_binding (a : Fin 8) :
    outer 12 1 (pivots 1 a) = outer1_12 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer1_13_binding (a : Fin 8) :
    outer 13 1 (pivots 1 a) = outer1_13 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer1_14_binding (a : Fin 8) :
    outer 14 1 (pivots 1 a) = outer1_14 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer1_15_binding (a : Fin 8) :
    outer 15 1 (pivots 1 a) = outer1_15 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer1_16_binding (a : Fin 8) :
    outer 16 1 (pivots 1 a) = outer1_16 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer1_17_binding (a : Fin 8) :
    outer 17 1 (pivots 1 a) = outer1_17 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer1_18_binding (a : Fin 8) :
    outer 18 1 (pivots 1 a) = outer1_18 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer1_19_binding (a : Fin 8) :
    outer 19 1 (pivots 1 a) = outer1_19 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer1_20_binding (a : Fin 8) :
    outer 20 1 (pivots 1 a) = outer1_20 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer1_21_binding (a : Fin 8) :
    outer 21 1 (pivots 1 a) = outer1_21 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer1_22_binding (a : Fin 8) :
    outer 22 1 (pivots 1 a) = outer1_22 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer1_23_binding (a : Fin 8) :
    outer 23 1 (pivots 1 a) = outer1_23 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer1_24_binding (a : Fin 8) :
    outer 24 1 (pivots 1 a) = outer1_24 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer1_25_binding (a : Fin 8) :
    outer 25 1 (pivots 1 a) = outer1_25 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer1_26_binding (a : Fin 8) :
    outer 26 1 (pivots 1 a) = outer1_26 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer1_27_binding (a : Fin 8) :
    outer 27 1 (pivots 1 a) = outer1_27 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer1_28_binding (a : Fin 8) :
    outer 28 1 (pivots 1 a) = outer1_28 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer1_29_binding (a : Fin 8) :
    outer 29 1 (pivots 1 a) = outer1_29 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer1_30_binding (a : Fin 8) :
    outer 30 1 (pivots 1 a) = outer1_30 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

private theorem outer1_31_binding (a : Fin 8) :
    outer 31 1 (pivots 1 a) = outer1_31 a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

theorem outerMode1_binding (q : Fin 32) (a : Fin 8) :
    outer q 1 (pivots 1 a) = outerMode1 q a := by
  fin_cases q
  · exact outer1_00_binding a
  · exact outer1_01_binding a
  · exact outer1_02_binding a
  · exact outer1_03_binding a
  · exact outer1_04_binding a
  · exact outer1_05_binding a
  · exact outer1_06_binding a
  · exact outer1_07_binding a
  · exact outer1_08_binding a
  · exact outer1_09_binding a
  · exact outer1_10_binding a
  · exact outer1_11_binding a
  · exact outer1_12_binding a
  · exact outer1_13_binding a
  · exact outer1_14_binding a
  · exact outer1_15_binding a
  · exact outer1_16_binding a
  · exact outer1_17_binding a
  · exact outer1_18_binding a
  · exact outer1_19_binding a
  · exact outer1_20_binding a
  · exact outer1_21_binding a
  · exact outer1_22_binding a
  · exact outer1_23_binding a
  · exact outer1_24_binding a
  · exact outer1_25_binding a
  · exact outer1_26_binding a
  · exact outer1_27_binding a
  · exact outer1_28_binding a
  · exact outer1_29_binding a
  · exact outer1_30_binding a
  · exact outer1_31_binding a

end Brent.Paper2.Archive.AmbientChart.ProjectedBasis
