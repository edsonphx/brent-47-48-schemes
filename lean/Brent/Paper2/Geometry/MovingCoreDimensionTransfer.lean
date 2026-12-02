import Brent.Paper2.Geometry.MovingCoreSliceInverse
import Brent.Paper2.RationalUpper

/-! The moving equations descend to the actual marked completion.
The map from the archived formal slice is surjective by the explicit
right inverse; strict prime chains therefore pull back. Compose with
the catalogue equivalence and the marked local-ring comparison. -/
namespace Brent.Paper2.Geometry.MovingCoreSlice
open MvPowerSeries
open Archive.SparseRat Archive.TransportCheck
open Archive.AnchorNormalization
open MovingCoreFrame
open ActualCoreDimension hiding mark scalar
open scoped BigOperators
noncomputable section

abbrev SLData := Archive.ActualTransport.actual

theorem raw_den_mark (e : Equation) :
    constantCoeff (rawEval rawContext (ActualCore.targetDen e))≠0 := by
  rw [raw_eval]
  change ((constantCoeff : S →+* Rat).comp polySeries)
    (Core.liftBase ActualCore.data (ActualCore.targetDen e))≠0
  rw [polySeries_mark,ActualCore.eval_liftBase]
  exact ActualCore.targetDen_unit e

theorem raw_aggregate_completed (e : Equation) :
    toCompletion (aggregate rawTuple e)=
      toCompletion (aggregate (rawSection rawContext) e) := by
  have hz := toCompletion_residual e
  change toCompletion (polySeries (Core.residual ActualCore.data e))=0 at hz
  unfold Core.residual at hz
  simp only [map_sub,map_mul,map_sum] at hz
  have h : toCompletion (rawEval rawContext (ActualCore.targetDen e))*
      toCompletion (aggregate rawTuple e)=
      toCompletion (rawEval rawContext (ActualCore.targetNum e)) := by
    rw [raw_eval]
    have h' := sub_eq_zero.mp hz
    simpa [RingHom.comp_apply,ActualCore.data,aggregate,rawTuple,
      MarkedCoreFrameBridge.rawMode,map_mul,map_sum] using h'
  have hs := congrArg toCompletion (raw_total_binding rawContext e)
  simp only [map_mul] at hs
  have hu : IsUnit (rawEval rawContext (ActualCore.targetDen e)) :=
    isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr (raw_den_mark e))
  exact (hu.map toCompletion).mul_left_cancel (h.trans hs.symm)

theorem normalized_aggregate_completed (e : Equation) :
    toCompletion (aggregate normalizedTuple e)=
      toCompletion (aggregate (normSection rawContext) e) := by
  change toCompletion (aggregate forwardRestore.tuple e)=_
  rw [forwardRestore.aggregate]
  change toCompletion (aggregate (transform (frame rawContext) rawTuple) e)=_
  rw [aggregate_transform,←section_transform rawContext e,aggregate_transform]
  simp only [tensorTransform,map_sum,map_mul,raw_aggregate_completed]

theorem normalized_section_target (e : Equation) :
    val (normalizedContext rawContext) (SLData.tensorDen e)*
      aggregate (normSection rawContext) e=
    val (normalizedContext rawContext) (SLData.tensorNum e) :=
  Archive.SectionBinding.actual_section_solves rawContext.E
    (normalizedBase rawContext) (normSection rawContext)
    (normalizedBase_binding rawContext) (norm_binding rawContext)
    (fun s m i => val_unit rawContext _
      (Archive.NormalizedSection.factor_units s m i))
    (val_unit rawContext _ Archive.NormalizedSection.common_unit)
    (fun i => val_unit rawContext _ (Archive.NormalizedSection.coordinate_units i)) e

theorem forward_startEval :
    forward.comp (PowerSeries.C.comp Archive.SixthLine.startEval)=
      (normalizedContext rawContext).E := by
  apply MvPolynomial.ringHom_ext
  · intro q
    change forward (PowerSeries.C (algebraMap Rat Archive.SixthLine.K q))=_
    rw [show PowerSeries.C (algebraMap Rat Archive.SixthLine.K q)=
      Archive.SixthLine.scalarC q from rfl,forward_C]
    simp [normalizedContext,Archive.SparsePullback.evalCoordinates,rawContext,context]
  · intro i
    change forward (PowerSeries.C (Archive.SixthLine.startEval (MvPolynomial.X i)))=_
    rw [show Archive.SixthLine.startEval (MvPolynomial.X i)=
      Archive.SixthLine.initialBase i by simp [Archive.SixthLine.startEval]]
    rw [forward_initialBase]
    simp [normalizedContext,Archive.SparsePullback.evalCoordinates]

theorem initial_value (p : Poly) :
    PowerSeries.constantCoeff (Archive.QRingTransportFlow.value
      Archive.SixthLine.ratMap Archive.SixthLine.flow.x p)=
      Archive.SixthLine.startEval (denote p) := by
  unfold Archive.QRingTransportFlow.value
  rw [Archive.QRingTransportFlow.constant_eval]
  have h : (fun i => PowerSeries.constantCoeff (Archive.SixthLine.flow.x i))=
      Archive.SixthLine.initialBase := by
    funext i
    rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply,Archive.SixthLine.flow.base0]
  rw [h]
  rfl

theorem initial_target_fraction (e : Equation) :
    Archive.SixthLine.startEval (denote (SLData.tensorDen e))*
      PowerSeries.constantCoeff (Archive.QRingTransportRestore.target
        SLData Archive.SixthLine.ratMap Archive.SixthLine.flow.x e)=
      Archive.SixthLine.startEval (denote (SLData.tensorNum e)) := by
  let D := Archive.QRingTransportFlow.value Archive.SixthLine.ratMap
    Archive.SixthLine.flow.x (SLData.tensorDen e)
  let N := Archive.QRingTransportFlow.value Archive.SixthLine.ratMap
    Archive.SixthLine.flow.x (SLData.tensorNum e)
  have h : D*(N*Brent.Paper2.Ambient.QSeriesRational.unitInv D)=N := by
    rw [mul_left_comm,Brent.Paper2.Ambient.QSeriesRational.mul_unitInv _ (Archive.SixthLine.target_units e),mul_one]
  have he := congrArg PowerSeries.constantCoeff h
  rw [map_mul] at he
  change PowerSeries.constantCoeff D *
    PowerSeries.constantCoeff (N*Brent.Paper2.Ambient.QSeriesRational.unitInv D)=
      PowerSeries.constantCoeff N at he
  simpa only [D,N,initial_value,Archive.QRingTransportRestore.target] using he

theorem forward_target (e : Equation) :
    forward (PowerSeries.C (PowerSeries.constantCoeff
      (Archive.QRingTransportRestore.target SLData Archive.SixthLine.ratMap
        Archive.SixthLine.flow.x e)))=
    aggregate (normSection rawContext) e := by
  have he := congrArg (forward.comp PowerSeries.C) (initial_target_fraction e)
  simp only [map_mul,RingHom.comp_apply] at he
  have hval (p : Poly) :
      forward (PowerSeries.C (Archive.SixthLine.startEval (denote p)))=
        val (normalizedContext rawContext) p :=
    DFunLike.congr_fun forward_startEval (denote p)
  rw [hval,hval] at he
  exact (val_unit (normalizedContext rawContext) _
    (Archive.ActualTransport.tensor_den_mark e)).mul_left_cancel
      (he.trans (normalized_section_target e).symm)

theorem completed_initial_residual (e : Equation) :
    toCompletion (forward (PowerSeries.C
      (Archive.SixthLine.initialResidual Archive.SixthLine.flow.x e)))=0 := by
  have h : forward (PowerSeries.C (Archive.SixthLine.initialResidual Archive.SixthLine.flow.x e))=
      aggregate normalizedTuple e-aggregate (normSection rawContext) e := by
    unfold Archive.SixthLine.initialResidual
    simp only [map_sub,map_sum,map_mul,forward_initialCore,forward_target,aggregate]
  rw [h,map_sub,normalized_aggregate_completed,sub_self]

abbrev SliceIdeal : Ideal Z := Closure.equationsIdeal
  (fun e => PowerSeries.C (Archive.SixthLine.initialResidual Archive.SixthLine.flow.x e))

def sliceToCompletion : (Z ⧸ SliceIdeal) →+* Completed :=
  Ideal.Quotient.lift SliceIdeal (toCompletion.comp forward) (by
    intro x hx
    have h : SliceIdeal≤RingHom.ker (toCompletion.comp forward) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨e,rfl⟩
      exact completed_initial_residual e
    exact h hx)

theorem slice_surjective : Function.Surjective sliceToCompletion := by
  intro y
  obtain ⟨z,hz⟩ := toCompletion_surjective y
  obtain ⟨x,hx⟩ := forward_surjective z
  exact ⟨Ideal.Quotient.mk SliceIdeal x,by
    change toCompletion (forward x)=y
    rw [hx,hz]⟩

/-- This map starts from the formal equations of the original ordered
DPS48 catalogue, not from an independently chosen core ring. -/
def catalogueToCompletion : CatalogueFormalComparison.Q →+* Completed :=
  sliceToCompletion.comp CatalogueSparseEquiv.catalogueToSlice.toRingHom

theorem catalogue_surjective : Function.Surjective catalogueToCompletion :=
  slice_surjective.comp CatalogueSparseEquiv.catalogueToSlice.surjective

theorem catalogue_lower (hr : Residual.ActualPhysicalClosure.ReceivingCompatible) :
    (151 : WithBot ℕ∞)≤ringKrullDim CatalogueFormalComparison.Q := by
  obtain ⟨l,hlen⟩ := Order.le_krullDim_iff.mp (completed_dimension hr)
  have hm : StrictMono (PrimeSpectrum.comap catalogueToCompletion) :=
    Monotone.strictMono_of_injective (fun a b h => Ideal.comap_mono h)
      (PrimeSpectrum.comap_injective_of_surjective _ catalogue_surjective)
  have h := Order.LTSeries.length_le_krullDim (l.map (PrimeSpectrum.comap catalogueToCompletion) hm)
  simpa only [LTSeries.map_length,hlen] using h

end
end Brent.Paper2.Geometry.MovingCoreSlice

namespace Brent.Paper2

/-- Exact local dimension at the original ordered rational DPS48
decomposition. Only the actual upstream receiving identity remains. -/
theorem dps48_localDimension_eq_151
    (hr : Residual.ActualPhysicalClosure.ReceivingCompatible) :
    ringKrullDim DPS48LocalRing=151 :=
  le_antisymm dps48_localDimension_le_151
    ((Geometry.MovingCoreSlice.catalogue_lower hr).trans
      Geometry.CatalogueFormalComparison.dimension_le)

/-- The geometric dimension lower bound and the modular rank lower
bound determine the rank of the same original ordered Jacobian. The
embedding-dimension inequality supplies its opposite rank bound. -/
theorem dps48_dimension_and_rank
    (hr : Residual.ActualPhysicalClosure.ReceivingCompatible) :
    ringKrullDim DPS48LocalRing=151 ∧ actualJacobian.rank=2153 := by
  have hdimension := dps48_localDimension_eq_151 hr
  refine ⟨hdimension,?_⟩
  rw [Matrix.rank_eq_finrank_span_cols]
  exact dps48_rank_of_dimension hdimension.ge

end Brent.Paper2
