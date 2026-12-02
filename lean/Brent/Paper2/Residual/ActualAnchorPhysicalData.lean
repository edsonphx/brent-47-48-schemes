import Brent.Paper2.Residual.ActualAnchorSliceBinding
import Brent.Paper2.Residual.ActualAnchorCyclicData
import Brent.Paper2.Residual.ActualAnchorGroups
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum.Prime

/-! Original physical parity coefficients and the power-basis slice binding
at the recovered modular anchor. -/
namespace Brent.Paper2.Residual.ActualAnchor
open scoped BigOperators
open Brent.Paper2.Spectral.TransferJacobian
local instance : Fact (Nat.Prime 3943) := ⟨by norm_num⟩


end Brent.Paper2.Residual.ActualAnchor
