import Brent.Paper2.Nonlinear.PhysicalWeightedInverse
import Brent.Paper2.Nonlinear.ActualAffineReceivingNormalization

/-! Sparse physical inverse formulas on the original nine-variable marked
field. The original source, physical coefficients, receiving reference and
selected formal root are unchanged. Every source exclusion is discharged
by the established actual-source theorems. -/
namespace Brent.Paper2.Nonlinear.ActualSparseSourceInverse

open Residual Receiving
open RelativeSourceSubstitution (K)
open RelativeGraphSource (movingBase moving_marked ne_of_regular)
open RelativeReceivingRoot (actualInput)
open ActualAffineReceivingNormalization (qInv xInv correction)
open PhysicalWeightedInverse
noncomputable section

private theorem graphOpen : GraphReflection.GraphOpen movingBase :=
  ActualReflectedTarget.graphOpen movingBase moving_marked

private theorem r_nonzero : movingBase.physical.r ≠ 0 :=
  ne_of_regular RelativeMovingRegular.r_regular (by decide)

/-- Exact physical formula for the first inverse multiplier. -/
theorem qInv_sparse : qInv = qInverse movingBase :=
  (qInverse_eq movingBase graphOpen RelativeActualPair.donor_det_nonzero
    r_nonzero ActualOddElimination.etaDen_nonzero).symm

/-- Exact physical formula for the second inverse multiplier. -/
theorem xInv_sparse : xInv = xInverse movingBase :=
  (xInverse_eq movingBase graphOpen RelativeActualPair.donor_det_nonzero
    r_nonzero ActualOddElimination.etaDen_nonzero).symm

/-- The marked correction is expressed through the two original physical
reference rows and the explicit sparse alternating inverse. -/
theorem correction_sparse : correction =
    PhysicalSource.D movingBase.physical 1 * weightedInverse movingBase *
      (ActualOddElimination.p movingBase 0 • ActualDonorDivision.Lrow movingBase 1 -
        ActualOddElimination.p movingBase 1 • ActualDonorDivision.Lrow movingBase 0) := by
  rw [correction, qInv_sparse, xInv_sparse, qInverse, xInverse]
  simp only [Matrix.mul_sub, Matrix.mul_smul]

/-- Q is a unit because of the exact physical source factors, with no
marked determinant evaluation required. -/
theorem Q_nonzero : (Q movingBase).det ≠ 0 :=
  PhysicalWeightedInverse.Q_nonzero movingBase graphOpen
    RelativeActualPair.donor_det_nonzero r_nonzero
    ActualOddElimination.etaDen_nonzero

end
end Brent.Paper2.Nonlinear.ActualSparseSourceInverse
