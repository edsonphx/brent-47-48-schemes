import Brent.Paper2.Nonlinear.OddReferenceCorrection
import Brent.Paper2.Nonlinear.ActualAffineReceivingNormalization
import Brent.Paper2.Nonlinear.OddReceivingParameterTransport

/-! Bind the odd-reference change of parameter to the original ruling.
The original moving multiplier is rewritten using the boundary correction.
Exact rational evaluations below certify only units in the existing
regular localization, never a generic vanishing identity. -/
namespace Brent.Paper2.Nonlinear.Receiving.OddReceivingParameters

open PhysicalSource OddReferenceCorrection
variable {F : Type*} [Field F] [CharZero F] [DecidableEq F]

def boundaryParameter (b : GraphBase F) (u : F) : F :=
  u * ruling b (gauge b) 0 / lambdaOne b

def denominator (b : GraphBase F) (u : F) : F :=
  etaPair b * boundaryParameter b u - 1

def transformedParameter (b : GraphBase F) (u : F) : F :=
  etaTrace b * boundaryParameter b u / denominator b u

end Brent.Paper2.Nonlinear.Receiving.OddReceivingParameters

namespace Brent.Paper2.Residual.ActualOddReceivingParameters
open Nonlinear Receiving Receiving.OddReferenceCorrection
open Receiving.OddReceivingParameters
open RelativeSourceSubstitution (K ctx)
open RelativeGraphSource (movingBase ne_of_regular)
open RelativeReceivingRoot (actualInput ruling_regular U_regular)
noncomputable section

local notation "g" => movingBase
local notation "v" => actualInput

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem lambdaOne_anchor : lambdaOne anchorBase = 255694563 / 16788349 := by
  decide +kernel

theorem lambdaOne_anchor_nonzero : lambdaOne anchorBase ≠ 0 := by
  rw [lambdaOne_anchor]
  norm_num

theorem lambdaOne_nonzero : lambdaOne g ≠ 0 :=
  ne_of_regular (RelativeAggregateRegular.boundaryRow_regular 2 0)
    lambdaOne_anchor_nonzero

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem dualZero_anchor : dualZero anchorBase = 2379989085 / 530503324 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem dualOne_anchor : dualOne anchorBase = -255694563 / 102019870 := by
  decide +kernel

theorem etaPair_anchor : etaPair anchorBase = -7735478312500 / 26314880851701 := by
  rw [etaPair, dualZero_anchor, dualOne_anchor,
    EtaArchive.correction_at_anchor 0, EtaArchive.correction_at_anchor 2,
    anchorEta_entries 0, anchorEta_entries 2]
  norm_num

theorem dualOne_regular : RegularAt.At ctx (dualOne g) (dualOne anchorBase) :=
  RegularAt.div ctx
    (RegularAt.neg ctx (RelativeAggregateRegular.boundaryRow_regular 2 0))
    (RelativeAggregateRegular.boundaryRow_regular 2 3)
    ActualOddReferenceCorrection.delta_anchor_nonzero

theorem dualZero_regular : RegularAt.At ctx (dualZero g) (dualZero anchorBase) :=
  RegularAt.div ctx
    (RegularAt.neg ctx (RegularAt.add ctx
      (RelativeAggregateRegular.boundaryRow_regular 0 0)
      (RegularAt.mul ctx dualOne_regular
        (RelativeAggregateRegular.boundaryRow_regular 0 3))))
    (RelativeAggregateRegular.boundaryRow_regular 0 1)
    ActualOddReferenceCorrection.alpha_anchor_nonzero

theorem eta_regular (j : Fin 3) :
    RegularAt.At ctx (EtaArchive.correction g j) (EtaArchive.correction anchorBase j) := by
  rw [EtaArchive.correction_at_anchor j]
  exact RelativeAggregateRegular.eta_regular j

theorem etaPair_regular : RegularAt.At ctx (etaPair g) (etaPair anchorBase) :=
  RegularAt.add ctx (RegularAt.mul ctx dualZero_regular (eta_regular 0))
    (RegularAt.mul ctx dualOne_regular (eta_regular 2))

theorem boundaryParameter_regular :
    RegularAt.At ctx (boundaryParameter g v.u)
      (boundaryParameter anchorBase anchorInput.u) :=
  RegularAt.div ctx (RegularAt.mul ctx U_regular (ruling_regular 0))
    (RelativeAggregateRegular.boundaryRow_regular 2 0) lambdaOne_anchor_nonzero

theorem denominator_regular :
    RegularAt.At ctx (denominator g v.u) (denominator anchorBase anchorInput.u) :=
  RegularAt.sub ctx (RegularAt.mul ctx etaPair_regular boundaryParameter_regular)
    (RegularAt.one ctx)

/-- This exact rational value certifies a denominator only. The
original marked deformation parameter equals one at this anchor. -/
theorem denominator_anchor :
    denominator anchorBase anchorInput.u = -144234144622240123 / 972987260617723 := by
  unfold denominator boundaryParameter
  rw [etaPair_anchor, anchor_ruling 0, lambdaOne_anchor]
  norm_num [anchorInput, anchorRuling]

theorem denominator_anchor_nonzero : denominator anchorBase anchorInput.u ≠ 0 := by
  rw [denominator_anchor]
  norm_num

/-- The actual odd-reference denominator is a unit on the original
marked formal source, with no hypothesis about a receiving commutator. -/
theorem denominator_nonzero : denominator g v.u ≠ 0 :=
  ne_of_regular denominator_regular denominator_anchor_nonzero

theorem original_correction_binding :
    rulingCorrection g = ActualAffineReceivingNormalization.correction := by
  simp only [rulingCorrection, ActualAffineReceivingNormalization.correction,
    ActualAffineReceivingNormalization.qInv, ActualAffineReceivingNormalization.xInv,
    Receiving.ActualOddElimination.p, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]

/-- Boundary normalization retains the original ruling coefficient.
The scale is accounted for in the deformation parameter. -/
theorem original_multiplier :
    1 + v.u • ActualAffineReceivingNormalization.correction =
      (1 : PhysicalSource.M8 (K := K)) +
        boundaryParameter g v.u • OddReferenceCorrection.correction g := by
  have hs := ActualOddReferenceCorrection.actual_ruling_scaling
  rw [original_correction_binding] at hs
  have h := congrArg (fun M : PhysicalSource.M8 (K := K) =>
    (v.u / lambdaOne g) • M) hs
  simp only [smul_smul] at h
  have hleft : (v.u / lambdaOne g) * lambdaOne g = v.u := by
    field_simp [lambdaOne_nonzero]
  have hright : (v.u / lambdaOne g) * ruling g (gauge g) 0 =
      boundaryParameter g v.u := by unfold boundaryParameter; ring
  rw [hleft, hright] at h
  exact congrArg (fun M : PhysicalSource.M8 (K := K) => 1 + M) h

/-- The transported multiplier uses the certified denominator and
the actual boundary correction, without replacing the selected ruling. -/
theorem transformed_multiplier :
    1 + v.u • ActualAffineReceivingNormalization.correction =
      (-denominator g v.u) •
        ((1 : PhysicalSource.M8 (K := K)) +
          transformedParameter g v.u • dualCorrection g) := by
  rw [original_multiplier]
  have hC : etaTrace g • ((1 : PhysicalSource.M8 (K := K)) * dualCorrection g) +
      etaPair g • (1 : PhysicalSource.M8 (K := K)) +
      OddReferenceCorrection.correction g * 1 = 0 := by
    simpa only [one_mul, mul_one] using ActualOddReferenceCorrection.actual_transport
  simpa only [mul_one, one_mul, denominator, transformedParameter] using
    OddReceivingParameterTransport.multiplier_transport
      (OddReferenceCorrection.correction g) (dualCorrection g) 1
      (etaTrace g) (etaPair g) (boundaryParameter g v.u) denominator_nonzero hC

end
end Brent.Paper2.Residual.ActualOddReceivingParameters
