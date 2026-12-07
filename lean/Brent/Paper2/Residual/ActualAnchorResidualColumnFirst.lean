import Brent.Paper2.Residual.ActualAnchorResidualColumnModel

/-! The first dense column certificate for the original fifth reference. -/
namespace Brent.Paper2.Residual.ActualAnchorResidualData
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem column_four_zero : ∀ i : Fin 64,
    columnModel 4 0 i=columnMatrix 4 i 0 := by decide +kernel

theorem Hcol_four_zero :
    ActualAnchor.Hcol 4 (ActualAnchor.group 4) 0 = fun i => columnMatrix 4 i 0 := by
  rw [Hcol_eq_model]
  exact funext column_four_zero

end Brent.Paper2.Residual.ActualAnchorResidualData
