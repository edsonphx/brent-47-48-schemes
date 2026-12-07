import Brent.Paper2.Residual.ActualAnchorSpectralEliminationFirstData
import Brent.Paper2.Residual.GaussianPivotNormalization

/-! The first normalized pivot is checked once by multiplication. The
subsequent row equation uses the literal pivot without repeating divisions. -/
namespace Brent.Paper2.Residual.ActualAnchorSpectralElimination
open GaussianEliminationStages
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
local instance : Fact (Nat.Prime 3943) := ⟨by norm_num⟩

def firstPivot : Array (ZMod 3943) := (rowsOfPacked firstState1Rows)[0]!

private theorem first_pivot_size : firstPivot.size=92 := by decide +kernel

private theorem first_pivot_product : ∀ j : Fin 92,
    firstPivot[j.val]! * ((rowsOfPacked firstState0Rows)[0]!)[0]! =
      ((rowsOfPacked firstState0Rows)[0]!)[j.val]! := by decide +kernel

theorem first_pivot_normalization :
    ((rowsOfPacked firstState0Rows)[0]!).map
      (fun x => x / ((rowsOfPacked firstState0Rows)[0]!)[0]!) = firstPivot := by
  apply normalizedPivot_eq_of_product
  · decide +kernel
  · decide +kernel
  · intro j hj
    have hj92 : j < 92 := by simpa only [first_pivot_size] using hj
    exact first_pivot_product ⟨j, hj92⟩

theorem first_shared_row_one :
    rowResultWithPivot 46 0 0 (rowsOfPacked firstState0Rows) firstPivot 1 =
      (rowsOfPacked firstState1Rows)[1]! := by decide +kernel

end Brent.Paper2.Residual.ActualAnchorSpectralElimination
