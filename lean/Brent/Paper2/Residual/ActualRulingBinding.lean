import Brent.Paper2.Nonlinear.ActualRulingRatio
import Brent.Paper2.Residual.ActualReflectedTarget
import Brent.Paper2.Residual.RelativeReceivingRoot

/-! The scalar ruling identity at the actual moving graph point.
All regularity requirements are discharged by the original marked
source lifts. -/
namespace Brent.Paper2.Residual.ActualRulingBinding
open Nonlinear Receiving
open RelativeSourceSubstitution (K ctx)
open RelativeGraphSource (movingBase moving_marked)
open RelativeReceivingRoot
open RelativeSpectralCoordinates
open ActualRulingRatio
noncomputable section

theorem ruling_matrix_nonzero :
    (ActualRulingRatio.rulingMatrix movingBase).det≠0 := by
  change (RelativeReceivingRoot.rulingMatrix movingBase (gauge movingBase)).det≠0
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (det_unit_of_regular ctx rulingMatrix_regular rulingMatrix_anchor_nonzero)).ne_zero

theorem scalar_cancellation :
    boundaryRow movingBase (gauge movingBase) 0 0*
      ruling movingBase (gauge movingBase) 0+
    boundaryRow movingBase (gauge movingBase) 2 0*
      ruling movingBase (gauge movingBase) 1=0 :=
  boundary_ruling movingBase
    (ActualReflectedTarget.graphOpen movingBase moving_marked)
    (ActualDonorWordSpan.delta_nonzero movingBase moving_marked)
    ruling_matrix_nonzero

/-- The normalized ratio used in the original two-root ruling chart. -/
theorem p0_nonzero : ruling movingBase (gauge movingBase) 0≠0 :=
  RelativeGraphSource.ne_of_regular (ruling_regular 0) (by decide)

theorem scalar_ratio :
    boundaryRow movingBase (gauge movingBase) 0 0+
      PhysicalReference.rulingRatio movingBase*
        boundaryRow movingBase (gauge movingBase) 2 0=0 := by
  unfold PhysicalReference.rulingRatio
  field_simp [p0_nonzero]
  linear_combination scalar_cancellation

end
end Brent.Paper2.Residual.ActualRulingBinding
