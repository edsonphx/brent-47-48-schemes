import Brent.Paper2.Nonlinear.ReceivingAnchorCertificates
import Brent.Paper2.Residual.ActualAnchorData
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

set_option Elab.async false

/-! Rational anchor from the original small_sources.json and four
correction slots evaluated directly from the original sparse
polynomial inputs. The target is independently stored by the
rank-84 certificate; no aggregate entry is used as a map input. -/
namespace Brent.Paper2.Nonlinear.Receiving
open PhysicalSource
open scoped BigOperators
abbrev F := ZMod 3943
local instance : Fact (Nat.Prime 3943) := ⟨by norm_num⟩
def red (q : Rat) : F := (q.num : F)/(q.den : F)
def anchorSourceF : Source F :=
  ⟨⟨3,5,6,3,-6,-5/2⟩,fun j => red (anchorEta j)⟩
def anchorInputF : Input F := ⟨1,red anchorInput.a,red anchorInput.b⟩
def anchorAggregateF (g : Fin 2) (h : Fin 8) : M8 (K:=F) :=
  cache (sliceChange (aggregate anchorSourceF anchorInputF g) h)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem actual_anchor_binding : ∀ g : Fin 2, ∀ h i j : Fin 8,
    anchorAggregateF g h i j=Residual.ActualAnchor.T g h i j := by
  intro g h
  fin_cases g <;> fin_cases h <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rational_anchor_binding : ∀ g : Fin 2, ∀ h i j : Fin 8,
    let q := anchorAggregate g h i j
    (q.den : F)≠0 ∧ red q=Residual.ActualAnchor.T g h i j := by
  have hp := funext anchor_ruling
  have he := funext anchorEta_entries
  intro g h
  fin_cases g <;> fin_cases h <;>
    simp only [anchorAggregate,sliceChange,aggregate,receiving,L,S,qo,oddMix,mn,
      anchorSource,hp,he] <;>
    decide +kernel
end Brent.Paper2.Nonlinear.Receiving
