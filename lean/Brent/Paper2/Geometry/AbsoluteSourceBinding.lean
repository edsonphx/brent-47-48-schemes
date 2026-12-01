import Brent.Paper2.Geometry.AbsoluteRawDescent
import Brent.Paper2.Residual.RelativeTargetBinding
import Brent.Paper2.Residual.RelativeChartAssembly

/-! Exact independence of the reference *frame*. All coordinates are
the actual source coordinates. The remaining free reference parameter
must be removed from the transcendence-degree argument separately. -/
namespace Brent.Paper2.Geometry.AbsoluteSourceBinding
open Nonlinear Residual
open RelativeFrame RelativeTransport AbsoluteRawDescent
open RelativeGraphSource (referenceBase movingBase reference_marked same_modulus)
open RelativeSourceSubstitution (K ctx Source)
open RelativeReceivingRoot (actualSource actualInput)
open RelativeFrameAt (frame actualFlat slices)

noncomputable def referenceUnit : (RelativeFrame.M (K:=K))ˣ :=
  (lowerGraph_unit_of_regular ctx referenceBase
    (RelativeFrameAt.lowerGraph_regular referenceBase reference_marked)).unit

theorem referenceUnit_val :
    (referenceUnit : RelativeFrame.M (K:=K))=lowerGraph referenceBase :=
  (lowerGraph_unit_of_regular ctx referenceBase
    (RelativeFrameAt.lowerGraph_regular referenceBase reference_marked)).unit_spec

theorem physical_binding (g : Fin 2) :
    undoReceiver referenceBase (full (slices g))=Bphysical g := by
  rw [RelativeFrameAt.slices_flat]
  unfold actualFlat
  exact undoReceiver_transport referenceBase actualSource actualInput frame
    referenceUnit referenceUnit_val g

theorem base_binding :
    OriginalFrames.graphSectionBase referenceBase.A referenceBase.T
      referenceBase.s referenceBase.r referenceBase.c=Bbase := by
  unfold Bbase
  rw [same_modulus]
  rfl

theorem aggregate_binding (p : AbsoluteAggregates.AggregateIndex) :
    entries referenceBase.A referenceBase.T referenceBase.s referenceBase.r
      referenceBase.c (fun g => undoReceiver referenceBase (full (slices g))) p=
      Bentries p := by
  rw [funext physical_binding,same_modulus]
  rfl

/-- No specialization of a fraction field at the receiver minor
is performed. The inverse relative frame is evaluated in the same
fraction field as the compatible source. -/
theorem evaluation_binding :
    AbsoluteAggregates.evaluation
      (OriginalFrames.graphSectionBase referenceBase.A referenceBase.T
        referenceBase.s referenceBase.r referenceBase.c)
      (entries referenceBase.A referenceBase.T referenceBase.s referenceBase.r
        referenceBase.c (fun g => undoReceiver referenceBase (full (slices g))))=
      Bmap := by
  rw [base_binding,funext aggregate_binding]
  rfl

end Brent.Paper2.Geometry.AbsoluteSourceBinding
