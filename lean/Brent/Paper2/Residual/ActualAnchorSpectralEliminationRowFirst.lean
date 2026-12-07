import Brent.Paper2.Residual.ActualAnchorSpectralEliminationFirstData
import Brent.Paper2.Residual.GaussianEliminationRows

/-! A nontrivial row certificate using the proved formula for the
original first Gaussian step. -/
namespace Brent.Paper2.Residual.ActualAnchorSpectralElimination
open GaussianEliminationStages
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
local instance : Fact (Nat.Prime 3943) := ⟨by norm_num⟩

theorem first_pivot_choice :
    pivotChoice 46 0 (rowsOfPacked firstState0Rows) = some 0 := by decide +kernel

theorem first_rowResult_one :
    rowResult 46 0 0 (rowsOfPacked firstState0Rows) 1 =
      (rowsOfPacked firstState1Rows)[1]! := by decide +kernel

end Brent.Paper2.Residual.ActualAnchorSpectralElimination
