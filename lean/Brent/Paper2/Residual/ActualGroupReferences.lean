import Brent.Paper2.Residual.ActualMovingFrameMark

/-! The actual R,S,Y references in all nine groups, including the
two moving divided rows and the four alternate divided columns.
Every mark is computed from the same physical pair and normal. -/
namespace Brent.Paper2.Residual.ActualGroupReferences
open scoped BigOperators
open MvPowerSeries
open RelativePivotHull (Hull)
open RelativeActualTensor (pair target difference)
open RelativePhysicalError (combine permute)
open ActualGroupFrames (W W_mark W_moving W_alternate)
open RelativeMovingFrames (physicalFrame physicalReceiver regularReference regularReference_binding upperSelect)
open RelativeReferenceLift
open RelativeNormal (hullJet hullJet_fst)
open RationalAnchor (I mode moving group)
noncomputable section

abbrev M (R : Type*) := Matrix I I R
abbrev PType := RelativeCenteredPair.RegularPair RelativeSourceSubstitution.ctx

def movingIndex (g : Fin 9) : Fin 2 := if g=1 then 0 else 1
theorem moving_group (g : Fin 9) (hg : moving g=true) :
    g=(if movingIndex g=0 then 1 else 2) := by
  fin_cases g <;> simp [moving,movingIndex] at hg ⊢

theorem alternate_mode (g : Fin 9) (hg : mode g≠0) : mode g=1 ∨ mode g=2 := by
  fin_cases g <;> simp [mode] at hg ⊢

def rawR (s : RelativeDivisor.CompatibleSource) (g : Fin 9) (k : Fin 4) : M Hull :=
  combine g (W s g) (pair 0) k

def rawS (s : RelativeDivisor.CompatibleSource) (g : Fin 9) (k : Fin 4) : M Hull :=
  combine g (W s g) (pair 1) k

def rawY (s : RelativeDivisor.CompatibleSource) (g : Fin 9) (k : Fin 4) : M Hull :=
  rawR s g k+rawS s g k

def targetY (s : RelativeDivisor.CompatibleSource) (g : Fin 9) (k : Fin 4) : M Hull :=
  combine g (W s g) target k

theorem combined_mark (s : RelativeDivisor.CompatibleSource) (g : Fin 9)
    (l : Fin 2) (k : Fin 4) :
    (combine g (W s g) (pair l) k).map constantCoeff=RationalAnchor.tt g l k := by
  have hW (i : Fin 4) (j : I) : constantCoeff (W s g i j)=RationalAnchor.W g i j :=
    congrFun (congrFun (W_mark s g) i) j
  have hT (k i j : I) : constantCoeff (pair l k i j)=RationalAnchor.T l k i j :=
    congrFun (congrFun (ActualAlternateMarks.pair_mark l k) i) j
  ext i j
  simp only [combine,RationalAnchor.tt,RationalAnchor.combine,Nonlinear.Receiving.cache_eq,
    Matrix.map_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,map_sum,map_mul,hW,
    permute,RationalAnchor.permute]
  split <;> try split <;> simp only [hT]

theorem rawR_mark (s : RelativeDivisor.CompatibleSource) (g : Fin 9) (k : Fin 4) :
    (rawR s g k).map constantCoeff=RationalAnchor.tt g 0 k :=
  combined_mark s g 0 k

theorem rawS_mark (s : RelativeDivisor.CompatibleSource) (g : Fin 9) (k : Fin 4) :
    (rawS s g k).map constantCoeff=(group g).S k :=
  combined_mark s g 1 k

theorem rawY_mark (s : RelativeDivisor.CompatibleSource) (g : Fin 9) (k : Fin 4) :
    (rawY s g k).map constantCoeff=(group g).Y k := by
  rw [rawY,Matrix.map_add,rawR_mark,rawS_mark]
  simp [group,Nonlinear.Receiving.cache_eq]

/-- The actual contraction of the common error tensor. In particular
the unregularized total uses the same 84-vector in all nine groups. -/
theorem error_binding (s : RelativeDivisor.CompatibleSource) (g : Fin 9) (k : Fin 4)
    (e : Fin 84 → Hull)
    (he : ∀ i, RelativeDivisor.residual i=RelativeParameter.parameter*e i) :
    rawY s g k=targetY s g k+
      RelativeParameter.parameter • PhysicalGroupPullback.errorMap g (W s g) k e := by
  have h := RelativeActualTensor.actual_pullback e he g (W s g) k
  have hc : combine g (W s g) difference k=rawY s g k-targetY s g k := by
    ext i j
    unfold combine rawY rawR rawS targetY difference permute
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.sum_apply,Matrix.smul_apply,
      smul_eq_mul]
    split <;> try split <;>
      simp [mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [hc] at h
  exact sub_eq_iff_eq_add.mp h

theorem targetY_mark (s : RelativeDivisor.CompatibleSource) (g : Fin 9)
    (k : Fin 4) (e : Fin 84 → Hull)
    (he : ∀ i, RelativeDivisor.residual i=RelativeParameter.parameter*e i) :
    (targetY s g k).map constantCoeff=(group g).Y k := by
  have h := congrArg (fun A : M Hull => A.map constantCoeff) (error_binding s g k e he)
  rw [rawY_mark,Matrix.map_add] at h
  have hz : (RelativeParameter.parameter • PhysicalGroupPullback.errorMap g (W s g) k e).map
      constantCoeff=0 := by
    ext i j
    simp [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,RelativeParameter.parameter_mark]
  rw [hz,add_zero] at h
  exact h.symm

theorem moving_raw (s : RelativeDivisor.CompatibleSource) (g : Fin 9)
    (hg : moving g=true) (k : Fin 4) (i j : I) :
    rawR s g k i j=(physicalFrame s (movingIndex g)*physicalReceiver)
      k (RelativeFrameAt.entryIndex i j) := by
  have hm : mode g=0 := by fin_cases g <;> simp [moving,mode] at hg ⊢
  have hw : W s g=physicalFrame s (movingIndex g) := by
    conv_lhs => rw [moving_group g hg]
    exact W_moving s _
  rw [rawR,hw]
  simp [combine,permute,hm,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.mul_apply,physicalReceiver,RelativeTransport.full,
    RelativeFrameAt.entryIndex_left,RelativeFrameAt.entryIndex_right]

def movingR (P : PType) (hP : P.T=RelativeFrameAt.slices)
    (s : RelativeDivisor.CompatibleSource) (hs : s.a=RelativeSourceSubstitution.a P)
    (g : Fin 9) (k : Fin 4) : M Hull :=
  fun i j => regularReference P hP s hs (movingIndex g) k (RelativeFrameAt.entryIndex i j)

theorem movingR_binding (P : PType) (hP : P.T=RelativeFrameAt.slices)
    (s : RelativeDivisor.CompatibleSource) (hs : s.a=RelativeSourceSubstitution.a P)
    (g : Fin 9) (hg : moving g=true) (k : Fin 4) :
    rawR s g k=RelativeParameter.parameter • movingR P hP s hs g k := by
  ext i j
  rw [moving_raw s g hg,regularReference_binding P hP s hs (movingIndex g)]
  rfl

theorem movingR_mark (P : PType) (hP : P.T=RelativeFrameAt.slices)
    (s : RelativeDivisor.CompatibleSource) (hs : s.a=RelativeSourceSubstitution.a P)
    (g : Fin 9) (hg : moving g=true) (k : Fin 4) :
    (movingR P hP s hs g k).map constantCoeff=RationalAnchor.regularReceiver g k := by
  ext i j
  change constantCoeff (regularReference P hP s hs (movingIndex g) k
    (RelativeFrameAt.entryIndex i j))=_
  rw [← Matrix.map_apply,RelativeMovingFrames.regularReference,dividedMatrix_mark]
  simp only [Matrix.mul_apply,map_sum,map_mul,RelativeTransport.full,physicalReceiver,
    RelativeFrameAt.entryIndex_left,RelativeFrameAt.entryIndex_right,
    ActualMovingFrameMark.physicalFrame_jet,ActualAlternateMarks.pair_jet]
  have hsum : (∑ l : I, upperSelect Rat k l*RationalAnchor.normal 0 l i j)=
      RationalAnchor.normal 0 ⟨k.val,by omega⟩ i j := by
    rw [Finset.sum_eq_single (⟨k.val,by omega⟩ : I)]
    · simp [RelativeMovingFrames.upperSelect]
    · intro l _ hl
      have hne : k.val≠l.val := by
        intro h; apply hl; exact Fin.ext h.symm
      simp [RelativeMovingFrames.upperSelect,hne]
    · simp
  simp only [TrivSqZeroExt.snd_sum,DualNumber.snd_mul,Finset.sum_add_distrib,
    hsum,← Finset.mul_sum,mul_assoc]
  fin_cases g <;> simp [moving,movingIndex] at hg ⊢ <;>
    simp [RationalAnchor.regularReceiver,RationalAnchor.velocity,
      Nonlinear.Receiving.cache_eq,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]

def R (P : PType) (hP : P.T=RelativeFrameAt.slices)
    (s : RelativeDivisor.CompatibleSource) (hs : s.a=RelativeSourceSubstitution.a P)
    (g : Fin 9) (k : Fin 4) : M Hull :=
  if hm : moving g=true then movingR P hP s hs g k
  else if ha : mode g≠0 then RelativeAlternateReferences.regular P hP s hs g
    (alternate_mode g ha) k
  else rawR s g k

theorem R_mark (P : PType) (hP : P.T=RelativeFrameAt.slices)
    (s : RelativeDivisor.CompatibleSource) (hs : s.a=RelativeSourceSubstitution.a P)
    (g : Fin 9) (k : Fin 4) :
    (R P hP s hs g k).map constantCoeff=RationalAnchor.regularReceiver g k := by
  unfold R
  split
  · exact movingR_mark P hP s hs g ‹_› k
  · split
    · exact ActualAlternateMarks.regular_mark P hP s hs g (alternate_mode g ‹_›) k
    · rw [rawR_mark]
      have h0 : mode g=0 := by contradiction
      have h1 : g≠1 := by intro he; subst g; contradiction
      have h2 : g≠2 := by intro he; subst g; contradiction
      simp [RationalAnchor.regularReceiver,h0,h1,h2]

theorem R_unit (P : PType) (hP : P.T=RelativeFrameAt.slices)
    (s : RelativeDivisor.CompatibleSource) (hs : s.a=RelativeSourceSubstitution.a P)
    (g : Fin 9) : IsUnit (R P hP s hs g 0) :=
  reference_unit _ (by rw [R_mark]; exact ActualAlternateMarks.receiver_anchor_unit g)

theorem S_unit (s : RelativeDivisor.CompatibleSource) (g : Fin 9) :
    IsUnit (rawS s g 0) := by
  apply reference_unit
  rw [rawS_mark]
  have h := Matrix.ext (fun i j => (RationalAnchor.reference_inverses g i j).2.2.1)
  exact isUnit_of_mul_isUnit_right (show IsUnit
    ((group g).Sinv*(group g).S 0) by rw [h]; exact isUnit_one)

theorem Y_unit (s : RelativeDivisor.CompatibleSource) (g : Fin 9) :
    IsUnit (rawY s g 0) := by
  apply reference_unit
  rw [rawY_mark]
  have h := Matrix.ext (fun i j => (RationalAnchor.reference_inverses g i j).1)
  exact isUnit_of_mul_isUnit_right (show IsUnit
    ((group g).Yinv*(group g).Y 0) by rw [h]; exact isUnit_one)

theorem targetY_unit (s : RelativeDivisor.CompatibleSource) (g : Fin 9)
    (e : Fin 84 → Hull)
    (he : ∀ i, RelativeDivisor.residual i=RelativeParameter.parameter*e i) :
    IsUnit (targetY s g 0) := by
  apply reference_unit
  rw [targetY_mark s g 0 e he]
  have h := Matrix.ext (fun i j => (RationalAnchor.reference_inverses g i j).1)
  exact isUnit_of_mul_isUnit_right (show IsUnit
    ((group g).Yinv*(group g).Y 0) by rw [h]; exact isUnit_one)

/-- Ratios in the divided receiver references act on the physical
raw receiver reference. The cancellation uses no division by h
in the hull, including in the alternate modes. -/
theorem R_ratio (P : PType) (hP : P.T=RelativeFrameAt.slices)
    (s : RelativeDivisor.CompatibleSource) (hs : s.a=RelativeSourceSubstitution.a P)
    (g : Fin 9) (k : Fin 4) :
    (R P hP s hs g k*(↑(R_unit P hP s hs g).unit⁻¹ : M Hull))*rawR s g 0=
      rawR s g k := by
  let u := (R_unit P hP s hs g).unit
  have hu : (u : M Hull)=R P hP s hs g 0 := (R_unit P hP s hs g).unit_spec
  have hratio : (R P hP s hs g k*(↑u⁻¹ : M Hull))*(u : M Hull)=R P hP s hs g k := by
    simp [Matrix.mul_assoc]
  by_cases hm : moving g=true
  · have hr (j : Fin 4) : R P hP s hs g j=movingR P hP s hs g j := dif_pos hm
    rw [movingR_binding P hP s hs g hm 0,movingR_binding P hP s hs g hm k,
      ← hr,← hr,← hu,Matrix.mul_smul,hratio]
  · by_cases ha : mode g≠0
    · have hr (j : Fin 4) : R P hP s hs g j=
          RelativeAlternateReferences.regular P hP s hs g (alternate_mode g ha) j := by
        simp [R,hm,ha]
      have hU : (u : M Hull)=
          ((ActualAlternateMarks.regular_unit P hP s hs g (alternate_mode g ha)).unit : M Hull) := by
        rw [hu,hr,(ActualAlternateMarks.regular_unit P hP s hs g (alternate_mode g ha)).unit_spec]
      have hu' := Units.ext hU
      change (R P hP s hs g k*(↑u⁻¹ : M Hull))*rawR s g 0=_
      rw [hr,hu',rawR,rawR,W_alternate s g (alternate_mode g ha)]
      exact ActualAlternateMarks.ratio_actual P hP s hs g (alternate_mode g ha) k
    · have hr (j : Fin 4) : R P hP s hs g j=rawR s g j := by simp [R,hm,ha]
      rw [← hr 0,← hu,hratio,hr]

end
end Brent.Paper2.Residual.ActualGroupReferences
