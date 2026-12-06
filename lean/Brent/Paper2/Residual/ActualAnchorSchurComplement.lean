import Brent.Paper2.Residual.ActualAnchorSchurData
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Exact Schur-complement certificates at the original modular anchor.
These scalar checks are independent of the 172- and 173-dimensional
inverse replays. -/
namespace Brent.Paper2.Residual.ActualAnchor

theorem schur_minor : schurPivot.det=1629 := by decide +kernel
theorem normal_derivative : schurDerivative normalReceiver 0 2=2831 := by decide +kernel

end Brent.Paper2.Residual.ActualAnchor
