import Brent.Paper2.Nonlinear.ReceivingAnchorModularCertificates
import Brent.Paper2.Residual.ActualAnchorData
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

set_option Elab.async false

/-! Exact modular and rational replay of the original receiving anchor
against the independently stored rank witness. -/
namespace Brent.Paper2.Nonlinear.Receiving
open PhysicalSource
open scoped BigOperators
local instance : Fact (Nat.Prime 3943) := ⟨by norm_num⟩
def anchorAggregateF (g : Fin 2) (h : Fin 8) : M8 (K:=F) :=
  cache (sliceChange (aggregate anchorSourceF anchorInputF g) h)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem actual_anchor_binding : ∀ g : Fin 2, ∀ h i j : Fin 8,
    anchorAggregateF g h i j=Residual.ActualAnchor.T g h i j := by
  have hp := funext anchor_ruling_f
  have he := funext anchorEta_entries
  intro g h i
  simp only [anchorAggregateF, cache_eq]
  fin_cases g <;> fin_cases h <;> fin_cases i <;>
    simp only [anchorAggregateF,sliceChange,aggregate,receiving,L,
      anchor_s_inverse_f,anchor_q_matrix_f,anchor_x_matrix_f] <;>
    (try simp only [qo,oddMix,mn,hp,anchorSourceF,he]) <;>
    decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rational_anchor_binding : ∀ g : Fin 2, ∀ h i j : Fin 8,
    let q := anchorAggregate g h i j
    (q.den : F)≠0 ∧ red q=Residual.ActualAnchor.T g h i j := by
  have hp := funext anchor_ruling
  have he := funext anchorEta_entries
  intro g h i
  simp only [anchorAggregate, cache_eq]
  fin_cases g <;> fin_cases h <;> fin_cases i <;>
    simp only [anchorAggregate,sliceChange,aggregate,receiving,L,
      anchor_s_inverse,anchor_q_matrix,anchor_x_matrix] <;>
    (try simp only [qo,oddMix,mn,anchorSource,hp,he]) <;>
    decide +kernel
end Brent.Paper2.Nonlinear.Receiving
