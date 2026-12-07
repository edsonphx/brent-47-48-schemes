import Brent.Paper2.Nonlinear.ActualParityReceivingCoefficients
import Brent.Paper2.Nonlinear.EtaArchivePolynomialBinding
import Brent.Paper2.Nonlinear.ParityEtaCoefficients

/-! The original archived eta coefficients at the actual parity
chart. All coefficients are bound to their original polynomial
definitions. The transformed eta denominator is proved nonzero
from the original characteristic-zero source and its trace unit;
no transformed graph-frame hypothesis is required for this binding. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Brent.Paper2.Residual.ActualParityEtaCorrection
open Nonlinear Receiving PhysicalSource
open Receiving.GraphReflection Receiving.DonorDivisionBoundary
open Receiving.DonorDivisionActualCoefficients Receiving.EtaDivisionData
open Receiving.ParityBoundaryCoefficients Receiving.ParityEtaCoefficients
open Receiving.OddReferenceCorrection ActualParityReceivingCoefficients
open RelativeSourceSubstitution (K ctx)
open RelativeGraphSource (movingBase moving_marked ne_of_regular)
noncomputable section

local notation "b" => movingBase
local notation "p" => movingBase.physical
local notation "p'" => parityInvolution p
local notation "b'" => dualGraph
local notation "o" => ActualReflectedTarget.graphOpen b moving_marked

theorem original_eta_matrix : etaMatrix b = etaValue p :=
  EtaArchivePolynomialBinding.correction_matrix b o.physical.A o.physical.z1
    o.oddScalar ActualOddElimination.etaDen_nonzero

theorem original_eta_zero : EtaArchive.correction b 0 = etaValue p 0 0 := by
  have h := congrArg (fun M : M2 (K := K) => M 0 0) original_eta_matrix
  simpa [etaMatrix] using h

theorem original_eta_one : EtaArchive.correction b 1 = etaValue p 0 1 := by
  have h := congrArg (fun M : M2 (K := K) => M 0 1) original_eta_matrix
  simpa [etaMatrix] using h

theorem original_eta_two : EtaArchive.correction b 2 = etaValue p 1 0 := by
  have h := congrArg (fun M : M2 (K := K) => M 1 0) original_eta_matrix
  simpa [etaMatrix] using h

theorem trace_physical : etaTrace b = parityTrace p := by
  rw [etaTrace, parityTrace, original_eta_zero, original_eta_one,
    original_eta_two, slope_physical]

/-- The rational marking is used only for nonvanishing of the
original trace, never as a substitute for a polynomial identity. -/
theorem trace_anchor_nonzero : etaTrace anchorBase ≠ 0 := by decide +kernel

theorem trace_regular : RegularAt.At ctx (etaTrace b) (etaTrace anchorBase) :=
  RegularAt.add ctx
    (RegularAt.add ctx (ActualOddReceivingParameters.eta_regular 1)
      (RegularAt.mul ctx ActualOddReferenceCorrection.slope_regular
        (ActualOddReceivingParameters.eta_regular 0)))
    (RegularAt.mul ctx RelativeMovingRegular.A_regular
      (ActualOddReceivingParameters.eta_regular 2))

theorem trace_nonzero : etaTrace b ≠ 0 :=
  ne_of_regular trace_regular trace_anchor_nonzero

/-- The transformed eta denominator is an actual certified unit,
not a new premise on the second physical chart. -/
theorem dual_denominator_nonzero : etaDen p' ≠ 0 := by
  intro he
  apply trace_nonzero
  rw [trace_physical, parityTrace_formula p o.physical.z1 o.physical.A
    o.oddScalar odd_graph_numerator_nonzero ActualOddElimination.etaDen_nonzero, he]
  simp

theorem dual_graph_denominator_nonzero : etaDen b'.physical ≠ 0 := by
  rw [dual_graph_physical]
  exact dual_denominator_nonzero

/-- Direct archive binding at the exchanged graph coordinates.
Only its four scalar denominator factors are needed. -/
theorem dual_eta_matrix : etaMatrix b' = etaValue p' := by
  have hz : b'.physical.z + 1 ≠ 0 := by
    rw [dual_graph_physical, parityInvolution_z1 p o.physical.z1]
    exact inv_ne_zero o.physical.z1
  have hl : lvN b'.physical ≠ 0 := by
    rw [dual_graph_physical, lvN_transform p o.physical.z1]
    exact div_ne_zero (neg_ne_zero.mpr o.refl) (pow_ne_zero 8 o.physical.z1)
  have ha : b'.physical.A ≠ 0 := by
    rw [dual_graph_physical]
    exact o.physical.A
  have h := EtaArchivePolynomialBinding.correction_matrix b' ha hz hl
    dual_graph_denominator_nonzero
  change etaMatrix b' = etaValue b'.physical at h
  rw [dual_graph_physical] at h
  exact h

theorem dual_eta_zero : EtaArchive.correction b' 0 = etaValue p' 0 0 := by
  have h := congrArg (fun M : M2 (K := K) => M 0 0) dual_eta_matrix
  simpa [etaMatrix] using h

theorem dual_eta_one : EtaArchive.correction b' 1 = etaValue p' 0 1 := by
  have h := congrArg (fun M : M2 (K := K) => M 0 1) dual_eta_matrix
  simpa [etaMatrix] using h

theorem dual_eta_two : EtaArchive.correction b' 2 = etaValue p' 1 0 := by
  have h := congrArg (fun M : M2 (K := K) => M 1 0) dual_eta_matrix
  simpa [etaMatrix] using h

theorem dual_alpha : boundaryAValue p' 0 0 = (alpha b)⁻¹ := by
  rw [boundaryA_diagonal_transform p o.physical.z1 o.physical.A o.refl
    odd_graph_numerator_nonzero, alpha_binding,
    boundaryA_diagonal p o.physical.A (xN_ne b o) o.oddScalar o.physical.z1]
  field_simp [o.physical.z1, o.refl, o.oddScalar, xN_ne b o,
    odd_graph_numerator_nonzero] <;> ring

theorem dual_delta : lowerC p' = (delta b)⁻¹ := by
  rw [lowerC_transform p o.physical.z1 o.refl, delta_scalar b o]
  unfold lowerC
  field_simp [o.physical.z1, o.refl, o.oddScalar] <;> ring

theorem dual_gamma : boundaryAValue p' 1 0 =
    -gamma b / (alpha b * delta b) := by
  rw [boundaryA_lower_transform p o.physical.z1 o.physical.A o.refl
    odd_graph_numerator_nonzero, gamma_binding, alpha_binding, delta_scalar b o,
    boundaryA_lower,
    boundaryA_diagonal p o.physical.A (xN_ne b o) o.oddScalar o.physical.z1]
  unfold lowerC
  field_simp [o.physical.A, o.physical.z1, o.refl, o.oddScalar, xN_ne b o,
    odd_graph_numerator_nonzero] <;> ring

/-- Both actual archived eta column entries satisfy the exact
physical boundary transition, with no open condition left over. -/
theorem actual_column_transport (i : Fin 2) :
    etaTrace b * etaMatrix b' i 0 +
      (transition p' * etaMatrix b) i 0 = 0 := by
  rw [trace_physical, dual_eta_matrix, original_eta_matrix]
  exact column_transport p o.physical.z1 o.physical.A (xN_ne b o)
    o.oddScalar o.refl odd_graph_numerator_nonzero
    ActualOddElimination.etaDen_nonzero dual_denominator_nonzero i

theorem eta_zero_transport :
    EtaArchive.correction b' 0 =
      -EtaArchive.correction b 0 / (alpha b * etaTrace b) := by
  have h := column_first p o.physical.z1 o.physical.A o.oddScalar o.refl
    odd_graph_numerator_nonzero ActualOddElimination.etaDen_nonzero
    dual_denominator_nonzero
  rw [← trace_physical, ← dual_eta_zero, ← original_eta_zero, dual_alpha] at h
  apply (eq_div_iff (mul_ne_zero ActualOddReferenceCorrection.alpha_nonzero
    trace_nonzero)).mpr
  field_simp [ActualOddReferenceCorrection.alpha_nonzero] at h
  linear_combination h

theorem eta_two_transport :
    EtaArchive.correction b' 2 =
      (gamma b * EtaArchive.correction b 0 - alpha b * EtaArchive.correction b 2) /
        (alpha b * delta b * etaTrace b) := by
  have h := column_second p o.physical.z1 o.physical.A (xN_ne b o)
    o.oddScalar o.refl odd_graph_numerator_nonzero
    ActualOddElimination.etaDen_nonzero dual_denominator_nonzero
  rw [← trace_physical, ← dual_eta_two, ← original_eta_zero, ← original_eta_two,
    dual_gamma, dual_delta] at h
  apply (eq_div_iff (mul_ne_zero
    (mul_ne_zero ActualOddReferenceCorrection.alpha_nonzero
      ActualOddReferenceCorrection.delta_nonzero) trace_nonzero)).mpr
  field_simp [ActualOddReferenceCorrection.alpha_nonzero,
    ActualOddReferenceCorrection.delta_nonzero] at h
  linear_combination h

theorem eta_one_transport :
    EtaArchive.correction b' 1 =
      (alpha b * delta b + cg p * delta b * EtaArchive.correction b 0 -
        b.A * gamma b * EtaArchive.correction b 0 +
        b.A * alpha b * EtaArchive.correction b 2) /
        (alpha b * delta b * etaTrace b) := by
  have h := parityTrace_involution p o.physical.z1 o.physical.A (xN_ne b o)
    o.oddScalar o.refl odd_graph_numerator_nonzero
    ActualOddElimination.etaDen_nonzero dual_denominator_nonzero
  rw [parityTrace, parityInvolution_twice p o.physical.z1,
    ← dual_eta_zero, ← dual_eta_one, ← dual_eta_two, ← trace_physical] at h
  change EtaArchive.correction b' 1 + cg p * EtaArchive.correction b' 0 +
    b.A * EtaArchive.correction b' 2 = (etaTrace b)⁻¹ at h
  rw [eta_zero_transport, eta_two_transport] at h
  field_simp [ActualOddReferenceCorrection.alpha_nonzero,
    ActualOddReferenceCorrection.delta_nonzero, trace_nonzero] at h ⊢
  linear_combination h

end
end Brent.Paper2.Residual.ActualParityEtaCorrection
