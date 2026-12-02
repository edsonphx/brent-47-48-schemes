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

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem slice_binding : ∀ g : Fin 2, ∀ k i j : I,
    sliceFromBasis g k i j=T g k i j := by
  intro g k
  fin_cases g <;> fin_cases k <;> decide +kernel

end Brent.Paper2.Residual.ActualAnchor
