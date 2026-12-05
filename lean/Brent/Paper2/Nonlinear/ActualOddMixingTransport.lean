import Brent.Paper2.Nonlinear.ActualOddReceivingParameters
import Brent.Paper2.Nonlinear.ActualOddDonorCorrection

/-!
The two actual odd pencils become even-form pencils with a common
nonzero scalar after the exact odd-reference correction. The three
new coefficients are taken from the original marked donor mix. This
calculation is in the original formal field, at its original root.

The dual pencils below still use the original physical source matrices.
Identification with the parity-transformed graph chart and transport of
its cross equations are subsequent obligations, not assumed here.
-/
namespace Brent.Paper2.Nonlinear.ActualOddMixingTransport
open Residual Receiving
open Receiving.OddReferenceCorrection
open Receiving.OddReceivingParameters
open RelativeSourceSubstitution (K)
open RelativeGraphSource (movingBase moving_marked)
open RelativeReceivingRoot (actualInput actualSource)
open ActualReceiverRemainder (M)
open ActualAffineReceivingNormalization (oddNormal odd_weight_actual)
open ActualOddDonorCorrection (mixing donorCorrection sourcePart odd_normal_exact)
open Receiving.DonorDivisionActualCoefficients (boundaryMatrix etaMatrix)
noncomputable section

local notation "g" => movingBase
local notation "v" => actualInput
local notation "p" => Receiving.ActualOddElimination.p g
local notation "u₀" => boundaryParameter g v.u
local notation "t" => denominator g v.u
local notation "u₁" => transformedParameter g v.u
local notation "Dsrc" => PhysicalSource.D g.physical
local notation "Rsrc" => PhysicalSource.R g.physical

def markedWeight : K := Receiving.qo actualSource v

theorem marked_weight_formula :
    markedWeight = 1 + v.a * lambdaZero g + v.b * lambdaOne g := by
  unfold markedWeight
  rw [Receiving.ActualOddElimination.qo_boundary]
  rfl

theorem marked_weight_nonzero : markedWeight ≠ 0 :=
  ActualReceiverAffine.qo_nonzero

/-- The original ruling direction is exactly the boundary-normalized
parameter times the original odd weight minus one. This equality
uses the moving ruling cancellation, not an evaluation at the anchor. -/
theorem correction_weight_exact :
    v.u * (v.b * p 0 - v.a * p 1) = u₀ * (markedWeight - 1) := by
  have hq : markedWeight - 1 =
      v.a * lambdaZero g + v.b * lambdaOne g := by
    rw [marked_weight_formula]
    ring
  have hp : lambdaZero g * p 0 + lambdaOne g * p 1 = 0 :=
    ActualRulingBinding.scalar_cancellation
  have hu : u₀ * lambdaOne g = v.u * p 0 := by
    unfold boundaryParameter
    exact div_mul_cancel₀ _ ActualOddReceivingParameters.lambdaOne_nonzero
  apply mul_left_cancel₀ ActualOddReceivingParameters.lambdaOne_nonzero
  rw [hq]
  calc
    _ = (v.u * p 0) * (v.a * lambdaZero g + v.b * lambdaOne g) := by
      linear_combination -(v.u * v.a) * hp
    _ = _ := by rw [← hu]; ring

def mixZero : K :=
  v.a * alpha g + u₀ * (markedWeight - 1) * EtaArchive.correction g 0
def mixMiddle : K :=
  v.a * beta g - v.b * g.A * delta g +
    u₀ * (markedWeight - 1) * EtaArchive.correction g 1
def mixOne : K :=
  v.a * gamma g + v.b * delta g +
    u₀ * (markedWeight - 1) * EtaArchive.correction g 2

/-- All four entries of the original marked donor mixing matrix
have the claimed exact scalar coordinates. -/
theorem mixing_matrix_exact :
    mixing v.b = !![mixZero, mixMiddle; mixOne, -mixZero] := by
  have hA : boundaryMatrix g 0 = !![alpha g, beta g; gamma g, -alpha g] := rfl
  rw [ActualOddDonorCorrection.mixing, hA,
    second_boundary_matrix g (ActualReflectedTarget.graphOpen g moving_marked),
    correction_weight_exact]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [mixZero, mixMiddle, mixOne, etaMatrix, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.head_fin_const] <;> ring

/-- The actual coefficients obey the transformed even trace plane.
Both boundary relations and the correction weight are proved on
the original marked source. -/
theorem mixing_trace_transport :
    t * (mixMiddle + slope g * mixZero + g.A * mixOne) =
      etaTrace g * u₀ * (dualZero g * mixZero + dualOne g * mixOne) := by
  have h := OddReferenceCorrectionAlgebra.receiving_plane_transport
    g.A (slope g) (alpha g) (beta g) (gamma g) (delta g)
    (EtaArchive.correction g 0) (EtaArchive.correction g 1)
    (EtaArchive.correction g 2) (lambdaZero g) (lambdaOne g)
    (dualZero g) (dualOne g) v.a v.b u₀
    (slope_relation g ActualOddReferenceCorrection.alpha_nonzero)
    (dual_linear_relation g ActualOddReferenceCorrection.alpha_nonzero)
    (dual_scale_relation g ActualOddReferenceCorrection.delta_nonzero)
  dsimp only at h
  simpa only [denominator, etaPair, etaTrace, mixZero, mixMiddle, mixOne,
    marked_weight_formula] using h

def dualA : K := -mixZero / (markedWeight * t)
def dualB : K := -mixOne / (markedWeight * t)

/-- The actual middle donor coefficient is the exact even-form
coefficient in the dual parameters. No new trace equation is assumed. -/
theorem dual_middle_coefficient :
    dualA * (-slope g + u₁ * dualZero g) +
      dualB * (u₁ * dualOne g - g.A) =
      -mixMiddle / (markedWeight * t) :=
  OddReceivingParameterTransport.even_coefficient
    g.A (slope g) (etaTrace g) (etaPair g) u₀ markedWeight
    mixZero mixMiddle mixOne (dualZero g) (dualOne g)
    ActualOddReceivingParameters.denominator_nonzero mixing_trace_transport

def originalMultiplier : M := 1 + v.u • ActualAffineReceivingNormalization.correction
def dualMultiplier : M := 1 + u₁ • dualCorrection g

theorem multiplier_exact : originalMultiplier = (-t) • dualMultiplier :=
  ActualOddReceivingParameters.transformed_multiplier

def dualEvenZero : M :=
  dualMultiplier * Rsrc 2 + dualA • Dsrc 2 +
    (dualA * (-slope g + u₁ * dualZero g) +
      dualB * (u₁ * dualOne g - g.A)) • Dsrc 3

def dualEvenOne : M :=
  dualMultiplier * Rsrc 3 + dualB • Dsrc 2 - dualA • Dsrc 3

private theorem source_part_exact (h : Fin 2) :
    sourcePart h = originalMultiplier * Rsrc (ActualNumerators.oddIndex h) := by
  simp only [sourcePart, originalMultiplier, Matrix.add_mul, Matrix.one_mul,
    Matrix.smul_mul]

private theorem donor_zero_exact :
    donorCorrection v.b 0 = mixZero • Dsrc 2 + mixMiddle • Dsrc 3 := by
  rw [donorCorrection, mixing_matrix_exact]
  rfl

private theorem donor_one_exact :
    donorCorrection v.b 1 = mixOne • Dsrc 2 + (-mixZero) • Dsrc 3 := by
  rw [donorCorrection, mixing_matrix_exact]
  rfl

theorem common_scale_nonzero : -markedWeight * t ≠ 0 :=
  mul_ne_zero (neg_ne_zero.mpr marked_weight_nonzero)
    ActualOddReceivingParameters.denominator_nonzero

private theorem multiplier_with_identity :
    originalMultiplier * (1 : M) = (-t) • ((1 : M) * dualMultiplier) := by
  simpa only [mul_one, one_mul] using multiplier_exact

/-- Exact matrix identity for the first physical odd receiving
pencil, with the common scale and original source retained. -/
theorem odd_zero_dual_even :
    oddNormal v.b 0 = (-markedWeight * t) • dualEvenZero := by
  have h := OddReceivingParameterTransport.odd_row_transport
    originalMultiplier dualMultiplier (1 : M) (1 : M)
    (Rsrc 2) (Dsrc 2) (Dsrc 3) markedWeight t mixZero mixMiddle
    marked_weight_nonzero ActualOddReceivingParameters.denominator_nonzero
    multiplier_with_identity
  simp only [one_mul, mul_one] at h
  rw [odd_normal_exact, odd_weight_actual]
  change markedWeight • sourcePart 0 + donorCorrection v.b 0 = _
  rw [source_part_exact, donor_zero_exact, ← add_assoc,
    dualEvenZero, dual_middle_coefficient]
  exact h

/-- The second physical odd receiving pencil has the very same
nonzero scale; its donor coefficients are the dual even reference. -/
theorem odd_one_dual_even :
    oddNormal v.b 1 = (-markedWeight * t) • dualEvenOne := by
  have h := OddReceivingParameterTransport.odd_row_transport
    originalMultiplier dualMultiplier (1 : M) (1 : M)
    (Rsrc 3) (Dsrc 2) (Dsrc 3) markedWeight t mixOne (-mixZero)
    marked_weight_nonzero ActualOddReceivingParameters.denominator_nonzero
    multiplier_with_identity
  have hs : -(-mixZero) / (markedWeight * t) = -dualA := by
    unfold dualA
    ring
  simp only [one_mul, mul_one, hs, neg_smul] at h
  rw [odd_normal_exact, odd_weight_actual]
  change markedWeight • sourcePart 1 + donorCorrection v.b 1 = _
  rw [source_part_exact, donor_one_exact, ← add_assoc, dualEvenOne]
  simpa only [sub_eq_add_neg, neg_smul] using h

end
end Brent.Paper2.Nonlinear.ActualOddMixingTransport
