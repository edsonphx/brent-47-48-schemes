import Brent.Paper2.Nonlinear.OddReferenceCorrectionAlgebra
import Brent.Paper2.Residual.ActualOddElimination
import Brent.Paper2.Residual.ActualRulingBinding

/-! The odd donor reference has an exact affine correction relation.

All coefficients below are read from the original boundary rows and eta
correction.  The proof uses the two established physical donor-division
identities.  It does not assume either receiving cross commutator, square
commutation, or an odd receiving row identity.  Rational evaluations in
the final section certify only that denominators are nonzero.
-/
namespace Brent.Paper2.Nonlinear.Receiving.OddReferenceCorrection
open PhysicalSource GraphReflection DonorDivisionActualCoefficients
open ActualDonorDivision
variable {F : Type*} [Field F] [CharZero F] [DecidableEq F]

def alpha (b : GraphBase F) : F := boundaryRow b (gauge b) 0 1
def beta (b : GraphBase F) : F := boundaryRow b (gauge b) 0 2
def gamma (b : GraphBase F) : F := boundaryRow b (gauge b) 0 3
def delta (b : GraphBase F) : F := boundaryRow b (gauge b) 2 3
def lambdaZero (b : GraphBase F) : F := boundaryRow b (gauge b) 0 0
def lambdaOne (b : GraphBase F) : F := boundaryRow b (gauge b) 2 0

/-- The quadratic slope in the odd reference chart is determined by
the actual first odd boundary row. -/
def slope (b : GraphBase F) : F := -(beta b + b.A * gamma b) / alpha b
def dualOne (b : GraphBase F) : F := -lambdaOne b / delta b
def dualZero (b : GraphBase F) : F :=
  -(lambdaZero b + dualOne b * gamma b) / alpha b

def oddRatio (b : GraphBase F) : M8 (K := F) :=
  D b.physical 2 * inv (D b.physical 3)
def oddQuadratic (b : GraphBase F) : M8 (K := F) :=
  (oddRatio b)^2 - slope b • oddRatio b - b.A • (1 : M8 (K := F))

def etaTrace (b : GraphBase F) : F :=
  EtaArchive.correction b 1 + slope b * EtaArchive.correction b 0 +
    b.A * EtaArchive.correction b 2
def etaPair (b : GraphBase F) : F :=
  dualZero b * EtaArchive.correction b 0 + dualOne b * EtaArchive.correction b 2

def firstNumerator (b : GraphBase F) : M8 (K := F) :=
  lambdaOne b • (1 : M8 (K := F)) + lambdaZero b • X b
def secondNumerator (b : GraphBase F) : M8 (K := F) :=
  dualOne b • (1 : M8 (K := F)) + dualZero b • oddRatio b

def correction (b : GraphBase F) : M8 (K := F) := inv (Q b) * firstNumerator b
def dualCorrection (b : GraphBase F) : M8 (K := F) :=
  secondNumerator b * inv (oddQuadratic b)

def rulingCorrection (b : GraphBase F) : M8 (K := F) :=
  inv (Q b) * (ruling b (gauge b) 0 • (1 : M8 (K := F)) - ruling b (gauge b) 1 • X b)

theorem slope_relation (b : GraphBase F) (ha : alpha b ≠ 0) :
    beta b + slope b * alpha b + b.A * gamma b = 0 := by
  unfold slope
  field_simp [ha] <;> ring

theorem dual_linear_relation (b : GraphBase F) (ha : alpha b ≠ 0) :
    dualZero b * alpha b + dualOne b * gamma b + lambdaZero b = 0 := by
  unfold dualZero
  field_simp [ha] <;> ring

theorem dual_scale_relation (b : GraphBase F) (hd : delta b ≠ 0) :
    dualOne b * delta b + lambdaOne b = 0 := by
  unfold dualOne
  field_simp [hd] <;> ring

/-- The two entries omitted from the second boundary row vanish
identically; its other two entries have the original source ratio. -/
theorem second_boundary_matrix (b : GraphBase F) (o : GraphOpen b) :
    boundaryMatrix b 2 = !![0, -(b.A * delta b); delta b, 0] := by
  rw [boundaryMatrix, DonorDivisionBoundary.boundary_b b o]
  unfold delta
  rw [DonorDivisionBoundary.boundary_b b o]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv] <;> ring

theorem normalized_mix (b : GraphBase F) (M : M2 (K := F)) (h : Fin 2)
    (hd : (D b.physical 3).det ≠ 0) :
    fullMix b M h * inv (D b.physical 3) =
      M h 0 • oddRatio b + M h 1 • (1 : M8 (K := F)) := by
  simp only [fullMix, Matrix.add_mul, Matrix.smul_mul,
    inv_right _ hd, oddRatio]

/-- Normalize the existing source division by the original odd
reference.  No receiving matrix appears in these two equations. -/
theorem division_rows (b : GraphBase F) (o : GraphOpen b)
    (hd : (D b.physical 1).det ≠ 0) (hl : (Lrow b 1).det ≠ 0)
    (hr : b.physical.r ≠ 0) (he : EtaDivisionData.etaDen b.physical ≠ 0)
    (hodd : (D b.physical 3).det ≠ 0) :
    (Q b * (EtaArchive.correction b 0 • oddRatio b +
        EtaArchive.correction b 1 • (1 : M8 (K := F))) =
      X b * (alpha b • oddRatio b + beta b • (1 : M8 (K := F))) -
        (b.A * delta b) • (1 : M8 (K := F))) ∧
    (Q b * (EtaArchive.correction b 2 • oddRatio b -
        EtaArchive.correction b 0 • (1 : M8 (K := F))) =
      X b * (gamma b • oddRatio b - alpha b • (1 : M8 (K := F))) +
        delta b • oddRatio b) := by
  have hrow (h : Fin 2) := congrArg
    (fun M : M8 (K := F) => M * inv (D b.physical 3))
    (actual_division b o hd hl hr he h)
  simp only [Matrix.add_mul, mul_assoc, normalized_mix b _ _ hodd] at hrow
  simp only [second_boundary_matrix b o] at hrow
  constructor
  · simpa [etaMatrix, boundaryMatrix, alpha, beta, neg_smul,
      sub_eq_add_neg] using hrow 0
  · simpa [etaMatrix, boundaryMatrix, alpha, gamma, neg_smul,
      sub_eq_add_neg] using hrow 1

/-- Exact full-source identity for the two donor correction numerators.
The scalar chart conditions are discharged by their physical definitions.
This is an identity over the entire stated field, not an anchor replay. -/
theorem cleared_transport (b : GraphBase F) (o : GraphOpen b)
    (hd : (D b.physical 1).det ≠ 0) (hl : (Lrow b 1).det ≠ 0)
    (hr : b.physical.r ≠ 0) (he : EtaDivisionData.etaDen b.physical ≠ 0)
    (hodd : (D b.physical 3).det ≠ 0)
    (ha : alpha b ≠ 0) (hdelta : delta b ≠ 0) :
    etaTrace b • (Q b * secondNumerator b) +
      etaPair b • (Q b * oddQuadratic b) +
      firstNumerator b * oddQuadratic b = 0 := by
  obtain ⟨h₀, h₁⟩ := division_rows b o hd hl hr he hodd
  exact OddReferenceCorrectionAlgebra.cleared_transport
    (Q b) (X b) (oddRatio b) b.A (slope b)
    (alpha b) (beta b) (gamma b) (delta b)
    (EtaArchive.correction b 0) (EtaArchive.correction b 1)
    (EtaArchive.correction b 2) (lambdaZero b) (lambdaOne b)
    (dualZero b) (dualOne b) h₀ h₁
    (slope_relation b ha) (dual_linear_relation b ha) (dual_scale_relation b hdelta)

/-- The normalized source corrections are affinely related.  The
only canceled factors are the two source quadratic matrices. -/
theorem transport (b : GraphBase F) (o : GraphOpen b)
    (hd : (D b.physical 1).det ≠ 0) (hl : (Lrow b 1).det ≠ 0)
    (hr : b.physical.r ≠ 0) (he : EtaDivisionData.etaDen b.physical ≠ 0)
    (hodd : (D b.physical 3).det ≠ 0)
    (ha : alpha b ≠ 0) (hdelta : delta b ≠ 0)
    (hQ : (Q b).det ≠ 0) (hQodd : (oddQuadratic b).det ≠ 0) :
    etaTrace b • dualCorrection b + etaPair b • (1 : M8 (K := F)) + correction b = 0 :=
  OddReferenceCorrectionAlgebra.cancel_transport
    (Q b) (oddQuadratic b) (secondNumerator b) (firstNumerator b)
    (inv (Q b)) (inv (oddQuadratic b)) (etaTrace b) (etaPair b)
    (inv_left _ hQ) (inv_right _ hQodd)
    (cleared_transport b o hd hl hr he hodd ha hdelta)

end Brent.Paper2.Nonlinear.Receiving.OddReferenceCorrection

namespace Brent.Paper2.Residual.ActualOddReferenceCorrection
open Nonlinear Receiving Receiving.OddReferenceCorrection
open RelativeSourceSubstitution (K ctx)
open RelativeGraphSource (movingBase moving_marked ne_of_regular)
noncomputable section

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem odd_reference_anchor_nonzero : (PhysicalSource.D anchorBase.physical 3).det ≠ 0 := by
  decide +kernel

theorem odd_reference_nonzero : (PhysicalSource.D movingBase.physical 3).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp
    (RelativeSpectralCoordinates.det_unit_of_regular ctx
      (RelativeMovingRegular.donor_regular 3) odd_reference_anchor_nonzero)).ne_zero

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem alpha_anchor_nonzero : alpha anchorBase ≠ 0 := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem delta_anchor_nonzero : delta anchorBase ≠ 0 := by decide +kernel

theorem alpha_nonzero : alpha movingBase ≠ 0 :=
  ne_of_regular (RelativeAggregateRegular.boundaryRow_regular 0 1) alpha_anchor_nonzero

theorem delta_nonzero : delta movingBase ≠ 0 :=
  ne_of_regular (RelativeAggregateRegular.boundaryRow_regular 2 3) delta_anchor_nonzero

theorem slope_regular : RegularAt.At ctx (slope movingBase) (slope anchorBase) :=
  RegularAt.div ctx
    (RegularAt.neg ctx (RegularAt.add ctx
      (RelativeAggregateRegular.boundaryRow_regular 0 2)
      (RegularAt.mul ctx RelativeMovingRegular.A_regular
        (RelativeAggregateRegular.boundaryRow_regular 0 3))))
    (RelativeAggregateRegular.boundaryRow_regular 0 1) alpha_anchor_nonzero

theorem odd_ratio_regular : RegularAt.MatAt ctx
    (oddRatio movingBase) (oddRatio anchorBase) :=
  RegularAt.matrix_mul ctx (RelativeMovingRegular.donor_regular 2)
    (RegularAt.matrix_inv ctx (RelativeMovingRegular.donor_regular 3)
      odd_reference_anchor_nonzero)

theorem odd_quadratic_regular : RegularAt.MatAt ctx
    (oddQuadratic movingBase) (oddQuadratic anchorBase) :=
  RegularAt.matrix_sub ctx
    (RegularAt.matrix_sub ctx
      (RelativeSpectralCoordinates.matrix_pow_regular ctx odd_ratio_regular 2)
      (RegularAt.matrix_smul ctx slope_regular odd_ratio_regular))
    (RegularAt.matrix_smul ctx RelativeMovingRegular.A_regular (RegularAt.matrix_one ctx))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem odd_quadratic_anchor_nonzero : (oddQuadratic anchorBase).det ≠ 0 := by decide +kernel

theorem odd_quadratic_nonzero : (oddQuadratic movingBase).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp
    (RelativeSpectralCoordinates.det_unit_of_regular ctx odd_quadratic_regular
      odd_quadratic_anchor_nonzero)).ne_zero

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem quadratic_anchor_nonzero : (Q anchorBase).det ≠ 0 := by decide +kernel

theorem quadratic_nonzero : (Q movingBase).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp
    (RelativeSpectralCoordinates.det_unit_of_regular ctx
      RelativeReceivingRoot.Q_regular quadratic_anchor_nonzero)).ne_zero

/-- Unconditional binding to the original marked characteristic-zero
source.  Its proof has no cross, square, or receiving-row hypothesis. -/
theorem actual_cleared_transport :
    etaTrace movingBase • (Q movingBase * secondNumerator movingBase) +
      etaPair movingBase • (Q movingBase * oddQuadratic movingBase) +
      firstNumerator movingBase * oddQuadratic movingBase = 0 :=
  cleared_transport movingBase
    (ActualReflectedTarget.graphOpen movingBase moving_marked)
    RelativeActualPair.donor_det_nonzero ActualOddElimination.Lrow_nonzero
    (ne_of_regular RelativeMovingRegular.r_regular (by decide))
    ActualOddElimination.etaDen_nonzero odd_reference_nonzero alpha_nonzero delta_nonzero

/-- Unconditional affine relation for the two actual source
corrections.  All matrix and scalar units come from the original
regular source and its original rational marking. -/
theorem actual_transport :
    etaTrace movingBase • dualCorrection movingBase +
      etaPair movingBase • (1 : PhysicalSource.M8 (K := K)) +
      correction movingBase = 0 :=
  transport movingBase
    (ActualReflectedTarget.graphOpen movingBase moving_marked)
    RelativeActualPair.donor_det_nonzero ActualOddElimination.Lrow_nonzero
    (ne_of_regular RelativeMovingRegular.r_regular (by decide))
    ActualOddElimination.etaDen_nonzero odd_reference_nonzero alpha_nonzero delta_nonzero
    quadratic_nonzero odd_quadratic_nonzero

/-- The correction in the affine relation is linked to the original
selected ruling by the established physical scalar cancellation.
No proportional ruling is substituted for the original coefficients. -/
theorem actual_ruling_scaling :
    lambdaOne movingBase • rulingCorrection movingBase =
      ruling movingBase (gauge movingBase) 0 • correction movingBase :=
  OddReferenceCorrectionAlgebra.ruling_transport (inv (Q movingBase)) (X movingBase)
    (lambdaZero movingBase) (lambdaOne movingBase)
    (ruling movingBase (gauge movingBase) 0) (ruling movingBase (gauge movingBase) 1)
    ActualRulingBinding.scalar_cancellation

/-- An unconditional correction identity containing the original
ruling coefficients themselves, with all normalization denominators
cleared. -/
theorem actual_original_ruling_transport :
    (ruling movingBase (gauge movingBase) 0 * etaTrace movingBase) •
        dualCorrection movingBase +
      (ruling movingBase (gauge movingBase) 0 * etaPair movingBase) •
        (1 : PhysicalSource.M8 (K := K)) +
      lambdaOne movingBase • rulingCorrection movingBase = 0 := by
  rw [actual_ruling_scaling]
  simpa only [smul_add, smul_smul, smul_zero] using
    congrArg (fun M : PhysicalSource.M8 (K := K) =>
      ruling movingBase (gauge movingBase) 0 • M) actual_transport

end
end Brent.Paper2.Residual.ActualOddReferenceCorrection
