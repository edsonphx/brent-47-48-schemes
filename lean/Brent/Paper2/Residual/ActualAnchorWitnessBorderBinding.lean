import Brent.Paper2.Residual.ActualAnchorWitnessMatrices
import Brent.Paper2.Residual.ActualAnchorWitnessBorder

/-! The original Schur-scalar statement reuses the existing literal adapter.
The original witness definitions and all scalar values are unchanged. -/
namespace Brent.Paper2.Residual.ActualAnchor

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem schur_scalar_value : lit (Fin.last 172) (Fin.last 172) -
    (lit.submatrix (fun _ : Fin 1 => Fin.last 172) Fin.castSucc * borderSolution) 0 0 = 2052 := by
  exact PhysicalWitness.literal_schur_scalar

end Brent.Paper2.Residual.ActualAnchor
