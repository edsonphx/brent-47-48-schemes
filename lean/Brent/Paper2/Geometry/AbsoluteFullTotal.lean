import Brent.Paper2.Geometry.AbsolutePencilCommutation

/-! Full 512-entry common total on the actual transverse hull.
The chart fixes the six base variables, and the assertion for arbitrary
base series is proved by exact substitution, not by finite truncation.
Only the existing receiving compatibility theorem is used upstream. -/
namespace Brent.Paper2.Geometry.AbsoluteFullTotal
open scoped BigOperators
open MvPowerSeries
open Nonlinear Residual
open RelativeTransport RelativeFrame AbsoluteGraphDescent AbsoluteRawDescent
open AbsoluteTransverseImage
open RelativePivotHull (Hull HullVars)
open RelativeTargetBinding (mapBase map_modulus mapPhysical physical_natural
  total_natural slice_natural)
noncomputable section

/-- Restriction of the pivot hull projection commutes with the
six-variable base substitution, coefficient by coefficient. -/
theorem project_base (p : RelativeTarget.BaseRing) :
    RelativePivotHull.project (subst RelativeTarget.baseIn p)=baseMap p := by
  have hvar (i : Fin 6) :
      RelativePivotHull.project (RelativeTarget.baseIn i)=baseIn i :=
    RelativePivotHull.project_free (Sum.inl i)
  have hzero (i : Fin 6) : constantCoeff (baseIn i)=0 := baseIn_zero i
  ext m
  change coeff m (killCompl RelativePivotHull.keep (subst RelativeTarget.baseIn p))=
    coeff m (subst baseIn p)
  rw [coeff_killCompl,coeff_subst (hasSubst_of_constantCoeff_zero
    RelativeTarget.baseIn_zero),coeff_subst (hasSubst_of_constantCoeff_zero hzero)]
  apply congrArg finsum
  funext d
  have hp :
      RelativePivotHull.project (d.prod (fun i e => RelativeTarget.baseIn i^e))=
        d.prod (fun i e => baseIn i^e) := by
    simp [Finsupp.prod,map_prod,map_pow,hvar]
  rw [← hp]
  rfl

/-- The inverse nonlinear chart fixes all base series. This follows
from the actual coordinate definition and composition of centered
substitutions; equality on variables alone is not used for an
arbitrary power series ring homomorphism. -/
theorem chart_base (p : RelativeTarget.BaseRing) :
    RelativeAugmentedChart.chart RelativeTarget.target
      RelativeTarget.target_mark RelativeTarget.target_normal
      (subst RelativeTarget.baseIn p)=subst RelativeTarget.baseIn p := by
  change subst (RelativeAugmentedChart.coordinates RelativeTarget.target)
    (subst RelativeTarget.baseIn p)=_
  rw [subst_comp_subst_apply
    (hasSubst_of_constantCoeff_zero RelativeTarget.baseIn_zero)
    (hasSubst_of_constantCoeff_zero
      (RelativeAugmentedChart.coordinates_mark RelativeTarget.target RelativeTarget.target_mark))]
  congr 1
  funext i
  rw [RelativeTarget.baseIn,substAlgHom_X
    (hasSubst_of_constantCoeff_zero
      (RelativeAugmentedChart.coordinates_mark RelativeTarget.target RelativeTarget.target_mark))]
  rfl

theorem solution_base (p : RelativeTarget.BaseRing) :
    RelativeTarget.solution (subst RelativeTarget.baseIn p)=baseMap p := by
  let E := RelativeAugmentedChart.chart RelativeTarget.target
    RelativeTarget.target_mark RelativeTarget.target_normal
  have h : E.symm (subst RelativeTarget.baseIn p)=subst RelativeTarget.baseIn p := by
    apply E.injective
    rw [RingEquiv.apply_symm_apply]
    exact (chart_base p).symm
  change RelativePivotHull.project (E.symm (subst RelativeTarget.baseIn p))=_
  rw [h,project_base]

theorem reference_map : mapBase fieldMap RelativeTarget.base=referenceBase := rfl

theorem reference_total (k : Fin 8) :
    (RelativeTarget.totalField k).map fieldMap=
      Receiving.sliceChange (Receiving.total
        (⟨referenceBase,fun _ => 0⟩ : Receiving.Source K)) k := by
  unfold RelativeTarget.totalField
  rw [slice_natural]
  have h : (fun j => (Receiving.total RelativeTarget.source j).map fieldMap)=
      Receiving.total (⟨referenceBase,fun _ => 0⟩ : Receiving.Source K) := by
    funext j
    rw [total_natural]
    change Receiving.total (⟨mapBase fieldMap RelativeTarget.base,fun _ => 0⟩ :
      Receiving.Source K) j=_
    rw [reference_map]
  rw [h]

theorem target_field (k i j : Fin 8) :
    emb (RelativeActualTensor.target k i j)=fieldMap (RelativeTarget.totalField k i j) := by
  unfold RelativeActualTensor.target
  rw [solution_base,← fieldMap_base,RelativeTarget.liftTotal_emb]

/-- All 512 entries, including the complementary grading coordinates. -/
theorem relative_total
    (hr : ActualPhysicalClosure.ReceivingCompatible) :
    relative 0+relative 1=
      change (full (Receiving.total
        (⟨referenceBase,fun _ => 0⟩ : Receiving.Source K))) := by
  have hz := (ActualPhysicalClosure.actual_total_of_receiving hr).1
  have h := RelativeActualTensor.total_of_residual_zero hz
  rw [AbsolutePencilCommutation.relative_full,AbsolutePencilCommutation.relative_full,
    slice_change]
  ext k j
  let i := (colPair j).1
  let l := (colPair j).2
  change emb (RelativeActualTensor.pair 0 k i l)+
    emb (RelativeActualTensor.pair 1 k i l)=
    Receiving.sliceChange (Receiving.total
      (⟨referenceBase,fun _ => 0⟩ : Receiving.Source K)) k i l
  rw [← map_add,← Matrix.add_apply,h k,target_field,← reference_total]
  rfl

theorem undoReceiver_add (b : Receiving.GraphBase K) (U V : Full (R:=K)) :
    undoReceiver b (U+V)=undoReceiver b U+undoReceiver b V := by
  simp only [undoReceiver,AbsolutePencilCommutation.undo_matrix,
    AbsolutePencilCommutation.unchange_matrix,Matrix.mul_add]

/-- Undo the slice change and actual graph frame, using only the
original graph-shift identity and the already constructed unit. -/
theorem undo_total
    (b : Receiving.GraphBase K) (B : (RelativeFrame.M (K:=K))ˣ)
    (hB : (B : RelativeFrame.M (K:=K))=lowerGraph b)
    (hg : ∀ h, OriginalTotal.graphShift b.A b.T b.c b.z b.y h=
      OriginalTotal.shiftFromPhysical b.physical h) :
    undoReceiver b (change (full (Receiving.total
      (⟨b,fun _ => 0⟩ : Receiving.Source K))))=
      stack (upperTensor b) (lowerTensor b) := by
  let s : Receiving.Source K := ⟨b,fun _ => 0⟩
  rw [undoReceiver,unchange_change,← stack_halves (Receiving.total s),
    upper_total s hg,lower_total s hg]
  unfold undoField
  rw [first_stack,second_stack,← hB]
  have hi : Receiving.inv (B : RelativeFrame.M (K:=K))=
      (↑B⁻¹ : RelativeFrame.M (K:=K)) := by
    apply Receiving.inv_of_left
    exact Units.inv_mul B
  rw [hi,← mul_assoc,Units.inv_mul,Matrix.one_mul]
  congr 1
  abel

end
end Brent.Paper2.Geometry.AbsoluteFullTotal
