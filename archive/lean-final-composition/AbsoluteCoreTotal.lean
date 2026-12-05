import Brent.Paper2.Geometry.AbsolutePencilBinding

/-! The transverse image satisfies the cleared equations of the
original five-base ordered core. This uses all 512 total entries
of the relative closure, then undoes the actual graph and mode
frames. No extra total-equality input is introduced. -/
namespace Brent.Paper2.Geometry.AbsoluteCoreTotal
open scoped BigOperators
open MvPowerSeries Brent.Formal
open Residual Nonlinear RegularAt
open AbsoluteTransverseImage AbsoluteRawDescent AbsoluteRankSeparation
open RelativeFrame RelativeTransport AbsoluteGraphDescent
open OriginalFrames OriginalTotal
noncomputable section

local notation "β" => referenceBase
local notation "b" => RelativeTarget.base
local notation "ctx" => RelativeTarget.ctx

theorem nonzero_at {q : Rat} {a : RelativeTarget.K}
    (h : At ctx a q) (hq : q≠0) : a≠0 := by
  obtain ⟨s,hs,hm⟩ := h
  intro hz
  have he : s=0 := ctx.inj (by rw [hs,hz,map_zero])
  exact hq (by rw [← hm,he,map_zero])

theorem gauge_open : GaugeOpen b.A b.T b.s b.r b.c := by
  have hA := RelativeTarget.A_regular
  have hT := RelativeTarget.T_regular
  have hs := RelativeTarget.s_regular
  have hr := RelativeTarget.r_regular
  exact ⟨nonzero_at hA (by decide),nonzero_at hT (by decide),
    nonzero_at (RegularAt.add ctx hA (RegularAt.one ctx)) (by decide),
    nonzero_at hs (by decide),nonzero_at hr (by decide),
    nonzero_at (RegularAt.add ctx hs hr) (by decide),
    nonzero_at (RegularAt.add ctx (RegularAt.one ctx) (RegularAt.mul ctx hs hr)) (by decide),
    nonzero_at (RegularAt.add ctx hA (RegularAt.pow ctx hT 2)) (by decide),
    nonzero_at RelativeTarget.c_regular (by decide)⟩

theorem reference_open : GaugeOpen β.A β.T β.s β.r β.c := by
  have h := gauge_open
  rw [reference_c]
  exact ⟨fun e => h.A (fieldMap.injective (by simpa using e)),
    fun e => h.T (fieldMap.injective (by simpa using e)),
    fun e => h.A1 (fieldMap.injective (by simpa using e)),
    fun e => h.s (fieldMap.injective (by simpa using e)),
    fun e => h.r (fieldMap.injective (by simpa using e)),
    fun e => h.sr (fieldMap.injective (by simpa using e)),
    fun e => h.sr1 (fieldMap.injective (by simpa using e)),
    fun e => h.k (fieldMap.injective (by simpa using e)),
    fun e => h.c (fieldMap.injective (by simpa using e))⟩

theorem original_open : OriginalFrames.UnitOpen
    (graphModuli β.A β.T β.s β.r β.c) := by
  have h := reference_open
  have hprod : 1+β.r*β.s≠0 := by simpa [mul_comm] using h.sr1
  constructor
  · simp [graphModuli,h.A,h.A1]
  · change 2*β.A/(β.A+1)-2≠0
    intro he
    field_simp [h.A1] at he
    linarith
  · simp [graphModuli,h.A,h.A1,hprod]
  · exact h.c
  · exact h.r
  · simp [graphModuli,h.A,h.T,h.s,h.r,h.A1]
  · rw [graph_d _ _ _ _ _ h]; simp [h.A,h.r,h.s,h.A1]
  · rw [graph_e _ _ _ _ _ h]; simp [h.A,h.r,h.sr,h.A1,add_comm]
  · rw [graph_n _ _ _ _ _ h]; simp [h.A,h.r,h.s,h.k,h.A1]

theorem section_base :
    sectionBase (graphModuli β.A β.T β.s β.r β.c)=Cbase := by
  have h := reference_open
  exact section_base_binding _ _ _ _ _ (by norm_num) h.A h.A1 h.r h.s
    (by simpa [add_comm] using h.sr) (by simpa [mul_comm] using h.sr1)

theorem solution_subst (p : RelativeTarget.BaseRing) :
    RelativeTarget.solution (subst RelativeTarget.baseIn p)=baseMap p := by
  let E := RelativeAugmentedChart.chart RelativeTarget.target
    RelativeTarget.target_mark RelativeTarget.target_normal
  have h : E (subst RelativeTarget.baseIn p)=subst RelativeTarget.baseIn p := by
    change subst (RelativeAugmentedChart.coordinates RelativeTarget.target)
      (subst RelativeTarget.baseIn p)=_
    rw [subst_comp_subst_apply
      (hasSubst_of_constantCoeff_zero RelativeTarget.baseIn_zero)
      (hasSubst_of_constantCoeff_zero
        (RelativeAugmentedChart.coordinates_mark RelativeTarget.target RelativeTarget.target_mark))]
    congr 1
    funext i
    rw [RelativeTarget.baseIn,substAlgHom_X]
    rfl
  have hi : E.symm (subst RelativeTarget.baseIn p)=subst RelativeTarget.baseIn p := by
    apply E.injective
    rw [RingEquiv.apply_symm_apply,h]
  change RelativePivotHull.project (E.symm (subst RelativeTarget.baseIn p))=_
  rw [hi]
  change subst _ (subst RelativeTarget.baseIn p)=_
  rw [subst_comp_subst_apply]
  · congr 1
    funext i
    exact RelativePivotHull.project_free (Sum.inl i)
  · exact hasSubst_of_constantCoeff_zero RelativeTarget.baseIn_zero
  · exact hasSubst_of_constantCoeff_zero (fun i => by simp)

theorem target_field (k i j : Fin 8) :
    emb (RelativeActualTensor.target k i j)=
      (RelativeTarget.totalField k).map fieldMap i j := by
  unfold RelativeActualTensor.target
  rw [solution_subst,← fieldMap_base,RelativeTarget.liftTotal_emb]
  rfl

theorem relative_total (hr : ActualPhysicalClosure.ReceivingCompatible) :
    relative 0+relative 1=
      full (fun k => (RelativeTarget.totalField k).map fieldMap) := by
  have h := RelativeActualTensor.total_of_residual_zero
    (ActualPhysicalClosure.actual_total_of_receiving hr).1
  ext k j
  have he := congrArg emb (congrArg
    (fun M : Matrix (Fin 8) (Fin 8) RelativePivotHull.Hull =>
      M (colPair j).1 (colPair j).2) (h k))
  rw [← target_field] at he
  simpa [relative,AbsoluteAggregates.relativeEntries,RelativeActualTensor.pair,
    RelativePairChart.map_pair,Matrix.map_apply,map_add,full,colPair,
    RelativeActualTensor.target] using he

theorem reference_shift (k : Fin 4) :
    graphShift β.A β.T β.c β.z β.y k=shiftFromPhysical β.physical k := by
  have h := gauge_open
  have hA := RelativeTarget.A_regular
  have hT := RelativeTarget.T_regular
  have hz := RelativeTarget.z_regular
  have hy := RelativeTarget.y_regular
  have hw := RelativeTarget.w_regular
  have hG : At ctx (PhysicalSource.G b.physical)
      (PhysicalSource.G Receiving.anchorBase.physical) := by
    unfold PhysicalSource.G PhysicalSource.G0 PhysicalSource.k
    repeat' first | assumption | apply RegularAt.add | apply RegularAt.sub |
      apply RegularAt.mul | apply RegularAt.pow | apply RegularAt.neg |
      apply RegularAt.nat | apply RegularAt.int | apply RegularAt.one | apply RegularAt.zero
  have hg : At ctx (ActualGraph.g1 b.A b.T b.z b.y)
      (ActualGraph.g1 Receiving.anchorBase.A Receiving.anchorBase.T
        Receiving.anchorBase.z Receiving.anchorBase.y) := by
    unfold ActualGraph.g1 ActualGraph.q ActualGraph.κbase ActualGraph.pencil
    repeat' first | assumption | apply RegularAt.add | apply RegularAt.sub |
      apply RegularAt.mul | apply RegularAt.pow | apply RegularAt.neg |
      apply RegularAt.nat | apply RegularAt.int | apply RegularAt.one | apply RegularAt.zero
  have he := graph_shift_binding b.A b.T b.s b.r b.z b.y h.A h.T h.A1
    (nonzero_at (RegularAt.sub ctx hA hT) (by decide))
    (nonzero_at (RegularAt.add ctx hA hT) (by decide))
    (nonzero_at (RegularAt.add ctx hT (RegularAt.one ctx)) (by decide))
    h.k (nonzero_at hz (by decide))
    (nonzero_at (RegularAt.add ctx hz (RegularAt.one ctx)) (by decide))
    (nonzero_at (RegularAt.add ctx hz (RegularAt.nat ctx 2)) (by decide))
    (nonzero_at hy (by decide)) (nonzero_at hw (by decide))
    (nonzero_at (RegularAt.add ctx hw hz) (by decide))
    (nonzero_at hG (by decide)) h.c (nonzero_at hg (by decide)) k
  have hf := congrArg (fun M : Matrix (Fin 8) (Fin 8) RelativeTarget.K =>
    M.map fieldMap) he
  rw [RelativeTargetBinding.shift_natural,RelativeTargetBinding.physical_natural] at hf
  have hgraph : (graphShift b.A b.T b.c b.z b.y k).map fieldMap=
      graphShift β.A β.T β.c β.z β.y k := by
    ext i j
    simp [graphShift,OriginalTotal.mix,graph,graphEven,graphOdd,lower,lowerRow,
      referenceBase,reference_c,Matrix.map_apply,Matrix.sum_apply,Matrix.smul_apply,
      smul_eq_mul,map_sum,map_mul,map_add,map_sub,map_div₀,map_pow,apply_ite]
  change (graphShift b.A b.T b.c b.z b.y k).map fieldMap=_ at hf
  rw [hgraph] at hf
  exact hf

theorem physical_total (hr : ActualPhysicalClosure.ReceivingCompatible) :
    Cphysical 0+Cphysical 1=stack (upperTensor β) (lowerTensor β) := by
  let s : Receiving.Source K := ⟨β,fun _ => 0⟩
  have h : relative 0+relative 1=change (full (Receiving.total s)) := by
    rw [relative_total hr,slice_change]
    congr 1
    funext k
    unfold RelativeTarget.totalField
    rw [RelativeTargetBinding.slice_natural]
    congr 1
    funext l
    exact RelativeTargetBinding.total_natural fieldMap RelativeTarget.source l
  have hsum : undoReceiver β (relative 0+relative 1)=
      Cphysical 0+Cphysical 1 := by
    simp only [undoReceiver,AbsolutePencilBinding.undo_matrix,
      AbsolutePencilBinding.unchange_matrix,Cphysical,Matrix.mul_add]
  rw [← hsum,h,undoReceiver,unchange_change,
    ← stack_halves (Receiving.total s),upper_total s reference_shift,
    lower_total s reference_shift]
  rw [undoField_unit β graphUnit graphUnit_val]
  unfold undo
  rw [first_stack,second_stack,second_stack]
  rw [← graphUnit_val]
  simp only [top,bottom,upperRight,lowerRight,zero_sub,sub_zero,one_mul]
  have hB : (↑graphUnit⁻¹ : RelativeFrame.M (K:=K))*
      (graphUnit : RelativeFrame.M (K:=K))=1 := Units.inv_mul _
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (↑graphUnit⁻¹ : RelativeFrame.M (K:=K)),
    hB,one_mul]
  congr 1
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc (↑graphUnit⁻¹ : RelativeFrame.M (K:=K)),
    hB,one_mul]
  abel

def sectionFactor (s : Core.FactorSlot) : K :=
  let p := AbsoluteAggregates.labelEquiv.symm s.1
  orderedFactor (graphModuli β.A β.T β.s β.r β.c) p.1 p.2
    (Fin.ofNat 3 (ActualCore.modeIndex s.2.1)) s.2.2

theorem section_factor_eq (g : Fin 2) (j : Fin 8) (m : Fin 3) (i : Fin 8) :
    sectionFactor (OriginalFrames.slot g j m i)=
      orderedFactor (graphModuli β.A β.T β.s β.r β.c) g j m i := by
  unfold sectionFactor OriginalFrames.slot
  rw [AbsoluteRawDescent.label_binding,show
    AbsoluteAggregates.labelEquiv.symm (MarkedSpectral.orderedLabel g j)=(g,j)
    from AbsoluteAggregates.labelEquiv.symm_apply_apply (g,j)]
  fin_cases m <;> rfl

theorem raw_total_section (hr : ActualPhysicalClosure.ReceivingCompatible)
    (e : Core.CoreEquation) :
    Centries (0,e)+Centries (1,e)=
      AbsoluteAggregates.aggregate sectionFactor 0 e+
      AbsoluteAggregates.aggregate sectionFactor 1 e := by
  let v := graphModuli β.A β.T β.s β.r β.c
  have hraw : raw β.A β.T β.s β.r β.c (Cphysical 0)+
      raw β.A β.T β.s β.r β.c (Cphysical 1)=
      raw β.A β.T β.s β.r β.c (stack (upperTensor β) (lowerTensor β)) := by
    rw [← physical_total hr]
    simp [raw,ungauge,Matrix.mul_add,Matrix.add_mul]
  have h := congrArg (fun F : Full (R:=K) =>
    F e.1 (pairCol (e.2.1,e.2.2))) hraw
  change Centries (0,e)+Centries (1,e)=_ at h
  rw [h]
  have hg := reference_open
  -- The sign and diagonal gauges cancel entry by entry before
  -- the ordinary three-mode frame is applied.
  have he (k : Fin 8) (i j : Fin 8) :
      ungauge β.A β.T β.s β.r β.c
        (stack (upperTensor β) (lowerTensor β)) k (pairCol (i,j)) =
      (if k.val<4 then pencil v 0 (Fin.ofNat 4 k.val)
        else pencil v 1 (Fin.ofNat 4 k.val)) i j := by
    rw [ungauge_entry,weight_pair]
    fin_cases k <;>
      simp only [stack,upperTensor,lowerTensor,flatten,colPair_pairCol,
        Fin.val_zero,Fin.val_one,Fin.reduceLT,if_true,if_false] <;>
      first
      | rw [← upper_binding _ _ _ _ _ _ _ hg]; unfold gaugedUpper
      | rw [← lower_binding _ _ _ _ _ hg]; unfold gaugedLower
    all_goals
      have hd : diagonalG β.A β.T β.s β.r i≠0 := by
        fin_cases i <;> simp [diagonalG,hg.A1,hg.sr,hg.T]
      have hc : diagonalG β.A β.T β.s β.r j*diagonalC β.c j≠0 := by
        fin_cases j <;> simp [diagonalG,diagonalC,hg.A1,hg.sr,hg.T,hg.c]
      unfold leftScale rightScale sign
      split_ifs <;> field_simp [hd,hc] <;> ring
  simp only [raw,Matrix.mul_apply,rightFrame,colPair_pairCol]
  rw [show (∑ q : Fin 64, (∑ l : Fin 8, frame0 v e.1 l*
      ungauge β.A β.T β.s β.r β.c (stack (upperTensor β) (lowerTensor β)) l q)*
      (frame1 v e.2.1 (colPair q).1*frame2 v e.2.2 (colPair q).2)) =
      ∑ q : Fin 8 × Fin 8, (∑ l : Fin 8, frame0 v e.1 l*
      ungauge β.A β.T β.s β.r β.c (stack (upperTensor β) (lowerTensor β)) l (pairCol q))*
      (frame1 v e.2.1 q.1*frame2 v e.2.2 q.2) by
    apply Fintype.sum_equiv columnEquiv
    intro q
    rw [pairCol_colPair]]
  simp_rw [he]
  simp only [AbsoluteAggregates.aggregate,AbsoluteAggregates.slot,
    ← label_binding,← show ∀ g s m i, OriginalFrames.slot g s m i=
      (OriginalFrames.groups g s,OriginalFrames.mode m,i) from fun _ _ _ _ => rfl]
  -- Expand the eight first-mode coordinates; the parity support
  -- selects precisely one group on each half.
  simp [Fintype.sum_prod_type,sectionFactor,orderedFactor,parityFactor,pencil,
    AbsoluteAggregates.labelEquiv,AbsoluteAggregates.label_bijective,
    Fin.sum_univ_succ,Matrix.mul_apply,OriginalFrames.frame,OriginalFrames.mode]
  ring

theorem field_cleared_total (hr : ActualPhysicalClosure.ReceivingCompatible)
    (e : Core.CoreEquation) :
    MvPolynomial.eval₂Hom (algebraMap Rat K) Cbase (ActualCore.targetDen e)*
      (Centries (0,e)+Centries (1,e))=
      MvPolynomial.eval₂Hom (algebraMap Rat K) Cbase (ActualCore.targetNum e) := by
  rw [raw_total_section hr,AbsoluteAggregates.total_eq]
  simp only [ActualCore.targetDen,ActualCore.targetNum,map_prod,map_sum,map_mul]
  symm
  apply ActualCore.cleared_sum
  intro s
  have hf (m : Fin 3) (i : Fin 8) :
      sectionFactor (s,OriginalFrames.mode m,i)*
        MvPolynomial.eval₂Hom (algebraMap Rat K) Cbase
          (ActualCore.den (s,OriginalFrames.mode m,i))=
        MvPolynomial.eval₂Hom (algebraMap Rat K) Cbase
          (ActualCore.num (s,OriginalFrames.mode m,i)) := by
    obtain ⟨g,j,h⟩ := MarkedSpectral.label_partition s
    subst s
    rw [← label_binding,← show OriginalFrames.slot g j m i=
      (OriginalFrames.groups g j,OriginalFrames.mode m,i) from rfl,
      section_factor_eq,← section_base]
    exact OriginalFrames.binding _ original_open g j m i
  simp only [ActualCore.termDen,ActualCore.termNum,map_mul]
  have h0 := hf 0 e.1
  have h1 := hf 1 e.2.1
  have h2 := hf 2 e.2.2
  change _*_=_ at h0 h1 h2
  rw [← h0,← h1,← h2]
  ring

def baseEntry (i : Core.Base) : AbsoluteMarkedSpectra.A :=
  Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl i))

theorem base_image (i : Core.Base) :
    AbsolutePencilBinding.image (baseEntry i)=Cbase i := by
  simp [AbsolutePencilBinding.image,baseEntry,Cmap,
    AbsoluteAggregates.evaluation,AbsoluteAggregates.outputs]

theorem total_in_quotient (hr : ActualPhysicalClosure.ReceivingCompatible)
    (e : Core.CoreEquation) :
    MvPolynomial.eval₂Hom (algebraMap Rat AbsoluteMarkedSpectra.A) baseEntry
      (ActualCore.targetDen e)*
      (AbsoluteMarkedSpectra.entry 0 e.1 e.2.1 e.2.2+
        AbsoluteMarkedSpectra.entry 1 e.1 e.2.1 e.2.2)=
    MvPolynomial.eval₂Hom (algebraMap Rat AbsoluteMarkedSpectra.A) baseEntry
      (ActualCore.targetNum e) := by
  apply AbsolutePencilBinding.image_injective
  have hb : AbsolutePencilBinding.image.comp
      (MvPolynomial.eval₂Hom (algebraMap Rat AbsoluteMarkedSpectra.A) baseEntry)=
      MvPolynomial.eval₂Hom (algebraMap Rat K) Cbase := by
    apply MvPolynomial.ringHom_ext
    · intro q; simp [AbsolutePencilBinding.image]
    · intro i; simp [base_image]
  simp only [map_mul,map_add,AbsolutePencilBinding.image_entry]
  rw [← RingHom.comp_apply,← RingHom.comp_apply,hb]
  exact field_cleared_total hr e

end
end Brent.Paper2.Geometry.AbsoluteCoreTotal
