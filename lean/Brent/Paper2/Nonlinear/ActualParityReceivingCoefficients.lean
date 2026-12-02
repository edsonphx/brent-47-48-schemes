import Brent.Paper2.Nonlinear.ActualOddMixingTransport
import Brent.Paper2.Nonlinear.ParityBoundaryCoefficients
import Brent.Paper2.Nonlinear.GraphParityInvolution

/-!
Identify the exact odd-reference coefficients with the physical
coefficients of the parity-transformed graph. No new marked source
is substituted for the original source. The nonvanishing of the odd
boundary numerator follows from its already certified marked unit,
not from an assumption about the transformed receiving equations.
-/
namespace Brent.Paper2.Residual.ActualParityReceivingCoefficients
open Nonlinear Receiving
open Receiving.GraphReflection
open Receiving.DonorDivisionBoundary
open Receiving.ParityBoundaryCoefficients
open Receiving.OddReferenceCorrection
open RelativeSourceSubstitution (K)
open RelativeGraphSource (movingBase moving_marked)
noncomputable section

local notation "b" => movingBase
local notation "p" => movingBase.physical
local notation "o" => ActualReflectedTarget.graphOpen b moving_marked

theorem lambdaZero_scalar (c : GraphBase K) (hc : GraphOpen c) :
    lambdaZero c = scalarA c.physical := by
  unfold lambdaZero scalarA
  rw [boundary_a c hc]
  rfl

theorem lambdaOne_scalar (c : GraphBase K) (hc : GraphOpen c) :
    lambdaOne c = scalarC c.physical := by
  unfold lambdaOne scalarC
  rw [boundary_b c hc]
  change -c.A*(1+(gauge c).lv)/(gauge c).lv =
    -c.A*(F c.physical*(c.z+1)+lvN c.physical)/lvN c.physical
  rw [gauge_lv c hc]
  field_simp [hc.refl, hc.oddScalar, hc.physical.z1] <;> ring

theorem delta_scalar (c : GraphBase K) (hc : GraphOpen c) :
    delta c = lowerC c.physical := by
  unfold delta lowerC
  rw [boundary_b c hc]
  change -1/(gauge c).lv = -(F c.physical*(c.z+1))/lvN c.physical
  rw [gauge_lv c hc]
  field_simp [hc.refl, hc.oddScalar, hc.physical.z1] <;> ring

theorem alpha_binding : alpha b = boundaryAValue p 0 0 := by
  unfold alpha
  rw [boundary_a b o]
  rfl

theorem beta_binding : beta b = boundaryAValue p 0 1 := by
  unfold beta
  rw [boundary_a b o]
  rfl

theorem gamma_binding : gamma b = boundaryAValue p 1 0 := by
  unfold gamma
  rw [boundary_a b o]
  rfl

/-- The existing marked alpha unit certifies the lower-left entry
of the odd physical graph numerator. -/
theorem odd_graph_numerator_nonzero : ON p 1 0 ≠ 0 := by
  intro hz
  have hn := ActualOddReferenceCorrection.alpha_nonzero
  rw [alpha_binding, boundaryA_diagonal p o.physical.A (xN_ne b o)
    o.oddScalar o.physical.z1, hz] at hn
  simp at hn

theorem slope_physical :
    slope b = PhysicalSource.cg (PhysicalSource.parityInvolution p) := by
  have ht := boundary_trace_identity p o.physical.z1 o.physical.A
    (xN_ne b o) o.oddScalar odd_graph_numerator_nonzero
  rw [← alpha_binding, ← beta_binding, ← gamma_binding] at ht
  unfold slope
  apply (div_eq_iff ActualOddReferenceCorrection.alpha_nonzero).2
  linear_combination -ht

theorem dualOne_physical :
    dualOne b = scalarC (PhysicalSource.parityInvolution p) := by
  have ht := scalar_row_second p o.physical.z1 o.oddScalar o.refl
  rw [← delta_scalar b o, ← lambdaOne_scalar b o] at ht
  unfold dualOne
  apply (div_eq_iff ActualOddReferenceCorrection.delta_nonzero).2
  linear_combination -ht

theorem dualZero_physical :
    dualZero b = scalarA (PhysicalSource.parityInvolution p) := by
  have ht := scalar_row_first p o.physical.z1 o.physical.A (xN_ne b o)
    o.oddScalar o.refl odd_graph_numerator_nonzero
  rw [← alpha_binding, ← gamma_binding, ← lambdaZero_scalar b o,
    ← dualOne_physical] at ht
  unfold dualZero
  apply (div_eq_iff ActualOddReferenceCorrection.alpha_nonzero).2
  linear_combination -ht

def dualGraph : GraphBase K := graphParityInvolution b

theorem dual_graph_physical :
    dualGraph.physical = PhysicalSource.parityInvolution p :=
  graphParityInvolution_physical b o.plus o.minus o.physical.z1

/-- In particular the dual physical slope is already the exact
graph coefficient of the parity-transformed chart. -/
theorem slope_graph : slope b = PhysicalSource.cg dualGraph.physical := by
  rw [dual_graph_physical]
  exact slope_physical

/-- Once the transformed graph open is supplied, its two original
boundary weights are identified without any further scalar identity.
The open condition itself is a separate geometric verification. -/
theorem dual_boundary_weights (h : GraphOpen dualGraph) :
    lambdaZero dualGraph = dualZero b ∧ lambdaOne dualGraph = dualOne b := by
  rw [lambdaZero_scalar dualGraph h, lambdaOne_scalar dualGraph h,
    dual_graph_physical, ← dualZero_physical, ← dualOne_physical]
  exact ⟨rfl,rfl⟩

end
end Brent.Paper2.Residual.ActualParityReceivingCoefficients
