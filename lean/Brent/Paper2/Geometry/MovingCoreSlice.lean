import Brent.Paper2.Geometry.ActualCoreDimension
import Brent.Paper2.Geometry.MovingCoreNormalization
import Brent.Paper2.Geometry.CatalogueSparseTransfer

/-! The actual moving substitution from the archived normalized
slice to the raw centered formal coordinate ring. All 141 symmetry
coordinates and the sixth-line variable are retained individually. -/
namespace Brent.Paper2.Geometry.MovingCoreSlice
open MvPowerSeries
open Archive.SparseRat Archive.TransportCheck
open Archive.AmbientChart Archive.AmbientChart.Differential
open Archive.AmbientChart.FormalSource hiding S
open Archive.AnchorNormalization
open MovingCoreFrame
open ActualCoreDimension hiding mark scalar
open scoped BigOperators
noncomputable section

abbrev SL := Archive.SixthLine.Flat
abbrev Z := Archive.SixthLine.Iterated
local notation "d" => ActualCore.data
local notation "mode" => MarkedCoreFrameBridge.rawMode

def context {σ : Type*} (x : Fin 6 → MvPowerSeries σ Rat)
    (hx : ∀ i,constantCoeff (x i)=1) : MarkedEvaluation (MvPowerSeries σ Rat) where
  E := MvPolynomial.eval₂Hom C x
  residue := constantCoeff
  marked := by
    intro p
    have h : (constantCoeff : MvPowerSeries σ Rat →+* Rat).comp
        (MvPolynomial.eval₂Hom C x)=MvPolynomial.eval (fun _ => 1) := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp
      · intro i; simp [hx]
    rw [←RingHom.comp_apply,h,eval_mark]
  reflect_unit := fun _ h => isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h)

def rawBase (i : Fin 5) : S := 1+X (Sum.inl (Sum.inl i))
def six {R : Type*} [One R] (x : Fin 5 → R) (i : Fin 6) : R :=
  if h : i.val<5 then x ⟨i.val,h⟩ else 1

theorem six_cast {R : Type*} [One R] (x : Fin 5 → R) (i : Fin 5) :
    six x i.castSucc=x i := by simp [six,i.isLt]

def rawContext : MarkedEvaluation S :=
  context (six rawBase) (by intro i; unfold six; split_ifs <;> simp [rawBase])

def polySeries : MvPolynomial V Rat →+* S :=
  MvPolynomial.coeToMvPowerSeries.ringHom.comp polynomialIn

theorem polySeries_X (x : V) :
    polySeries (MvPolynomial.X x)=X (Sum.inl x)+C (Core.marked d x) := by
  simp [polySeries,polynomialIn]

theorem polySeries_C (q : Rat) : polySeries (MvPolynomial.C q)=C q := by
  simp [polySeries,polynomialIn]

theorem polySeries_mark : (constantCoeff : S →+* Rat).comp polySeries=
    MvPolynomial.eval (Core.marked d) := by
  apply MvPolynomial.ringHom_ext
  · intro q; simp [polySeries_C]
  · intro x; simp [polySeries_X]

theorem raw_eval : rawEval rawContext=polySeries.comp (Core.liftBase d) := by
  apply MvPolynomial.ringHom_ext
  · intro q; simp [rawEval,rawContext,context,Core.liftBase,polySeries_C]
  · intro i
    simp [rawEval,rawContext,context,six_cast,rawBase,Core.liftBase,
      polySeries_X,Core.marked,ActualCore.data,add_comm]

def rawTuple : Archive.AnchorNormalization.Tuple S :=
  fun s m i => polySeries (Core.factor d (s,mode m,i))

theorem rawTuple_mark (s : Fin 16) (m : Fin 3) (i : Fin 8) :
    constantCoeff (rawTuple s m i)=ActualCore.markFactor (s,mode m,i) := by
  change ((constantCoeff : S →+* Rat).comp polySeries) (Core.factor d _)=_
  rw [polySeries_mark,ActualCore.eval_core_factor]
  rfl

theorem raw_factor_anchor (a : Core.AnchorSlot) :
    Core.factor d (d.anchors a)=MvPolynomial.C (d.anchorValue a) := by
  classical
  have h : d.anchors a∈Set.range d.anchors := ⟨a,rfl⟩
  rw [Core.factor,dif_pos h]
  congr 1
  exact d.anchors_inj (Classical.choose_spec h)

def ra (s : Fin 16) : Fin 8 := ActualCore.anchorIndex s 0
def rb (s : Fin 16) : Fin 8 := ActualCore.anchorIndex s 1

theorem rawTuple_anchor0 (s : Fin 16) :
    rawTuple s 0 (ra s)=C (ActualCore.markFactor (s,.u,ra s)) := by
  change polySeries (Core.factor d (d.anchors (s,0)))=C (d.anchorValue (s,0))
  rw [raw_factor_anchor,polySeries_C]

theorem rawTuple_anchor1 (s : Fin 16) :
    rawTuple s 1 (rb s)=C (ActualCore.markFactor (s,.v,rb s)) := by
  change polySeries (Core.factor d (d.anchors (s,1)))=C (d.anchorValue (s,1))
  rw [raw_factor_anchor,polySeries_C]

theorem raw_anchor_units : ∀ s : Fin 16,
    ActualCore.markFactor (s,.u,ra s)≠0 ∧ ActualCore.markFactor (s,.v,rb s)≠0 := by decide

theorem rawTuple_unit0 (s : Fin 16) : IsUnit (rawTuple s 0 (ra s)) := by
  rw [rawTuple_anchor0]
  exact (isUnit_iff_ne_zero.mpr (raw_anchor_units s).1).map C

theorem rawTuple_unit1 (s : Fin 16) : IsUnit (rawTuple s 1 (rb s)) := by
  rw [rawTuple_anchor1]
  exact (isUnit_iff_ne_zero.mpr (raw_anchor_units s).2).map C

-- Certify the marked values of the original frame coefficients once,
-- rather than evaluating the polynomial coefficients for every term.
-- The original moving polynomial matrices remain unchanged.
private def markedFrameDen : Fin 3 → Rat := ![-256,32,256]

private def markedFrameNum : Fin 3 → Fin 8 → Fin 8 → Rat :=
  ![![![256,256,0,256,0,-512,512,-512],
      ![0,0,0,0,0,-256,0,0],
      ![-128,-128,128,-128,-128,128,0,256],
      ![0,0,0,0,-256,0,0,0],
      ![0,0,0,0,0,0,-256,0],
      ![-256,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,-256],
      ![-256,0,0,-256,0,512,-512,512]],
    ![![16,-16,32,16,-16,0,-32,0],
      ![32,0,0,0,0,0,0,0],
      ![0,0,0,32,0,0,0,0],
      ![-16,16,0,16,16,0,0,0],
      ![0,0,0,0,0,32,0,0],
      ![0,0,0,0,0,0,32,0],
      ![0,0,16,16,0,-16,-32,16],
      ![0,32,0,0,0,0,0,0]],
    ![![256,0,0,0,0,0,0,0],
      ![0,256,0,0,0,0,0,0],
      ![256,0,-256,-256,-256,-512,-256,-256],
      ![0,0,0,256,0,0,0,0],
      ![-256,0,256,0,0,512,512,0],
      ![0,256,0,256,0,256,256,256],
      ![0,0,0,0,0,0,0,256],
      ![0,0,0,0,0,256,0,0]]]

open MovingCoreFrameData in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem markedFrameDen_eq : ∀ m : Fin 3,
    mark (frameMatrix m).den=markedFrameDen m := by decide +kernel

open MovingCoreFrameData in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem markedFrameNum_eq : ∀ (m : Fin 3) (i j : Fin 8),
    mark (matNum (frameMatrix m) i j)=markedFrameNum m i j := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem transformed_mark_factored : ∀ (s : Fin 16) (m : Fin 3) (i : Fin 8),
    (∑ j : Fin 8, markedFrameNum m i j / markedFrameDen m *
      ActualCore.markFactor (s,mode m,j))=coreMark s m i := by decide +kernel

open MovingCoreFrameData in
theorem transformed_mark_data : ∀ s m i,
    (∑ j : Fin 8, mark (matNum (frameMatrix m) i j) /
      mark (frameMatrix m).den * ActualCore.markFactor (s,mode m,j))=
      coreMark s m i := by
  intro s m i
  simp only [markedFrameNum_eq,markedFrameDen_eq]
  exact transformed_mark_factored s m i

def transformed := transform (frame rawContext) rawTuple

theorem transformed_mark (s : Fin 16) (m : Fin 3) (i : Fin 8) :
    constantCoeff (transformed s m i)=coreMark s m i := by
  unfold transformed transform
  simp only [Matrix.mulVec,dotProduct,map_sum,map_mul,rawTuple_mark]
  change (∑ j : Fin 8,rawContext.residue (frame rawContext m i j) *
    ActualCore.markFactor (s,mode m,j))=_
  simp only [frame,fraction_mark]
  exact transformed_mark_data s m i

def na (s : Fin 16) : Fin 8 := anchor s 0
def nb (s : Fin 16) : Fin 8 := anchor s 1

def forwardRestore : Restored transformed na nb
    (fun s => C (coreMark s 0 (na s))) (fun s => C (coreMark s 1 (nb s))) :=
  restore transformed na nb _ _
    (fun s => isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr
      (by rw [transformed_mark]; exact anchor_units s 0)))
    (fun s => isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr
      (by rw [transformed_mark]; exact anchor_units s 1)))
    (fun s => (isUnit_iff_ne_zero.mpr (anchor_units s 0)).map C)
    (fun s => (isUnit_iff_ne_zero.mpr (anchor_units s 1)).map C)

def normalizedTuple := forwardRestore.tuple

theorem normalizedTuple_mark (s : Fin 16) (m : Fin 3) (i : Fin 8) :
    constantCoeff (normalizedTuple s m i)=coreMark s m i := by
  rw [normalizedTuple,forwardRestore.mark constantCoeff
    (fun s => by rw [transformed_mark]; exact anchor_units s 0)
    (fun s => by rw [transformed_mark]; exact anchor_units s 1)
    (fun s => by rw [transformed_mark,constantCoeff_C])
    (fun s => by rw [transformed_mark,constantCoeff_C])]
  exact transformed_mark s m i

def sourceValues (i : Source) : S :=
  if i=Archive.SixthLine.cut then X (Sum.inr 141)
  else if h : i.val<141 then X (Sum.inr ⟨i.val,by omega⟩)
  else if i.val<147 then normalizedBase rawContext (Fin.ofNat 6 (i.val-141))-1
  else let s := freeSlot (Fin.ofNat 352 (i.val-147))
       normalizedTuple s.1 s.2.1 s.2.2-C (coreMark s.1 s.2.1 s.2.2)

theorem source_cut : sourceValues Archive.SixthLine.cut=X (Sum.inr 141) := by simp [sourceValues]

theorem source_sym (j : Fin 141) :
    sourceValues (symParam j)=X (Sum.inr ⟨j.val,by omega⟩) := by
  simp [sourceValues,Archive.SixthLine.sym_retained,symParam,j.isLt]

theorem source_base (j : Fin 6) (hj : j≠2) :
    sourceValues (baseIndex j)=normalizedBase rawContext j-1 := by
  have hn : baseIndex j≠Archive.SixthLine.cut := Archive.SixthLine.base_retained j hj
  have h1 : ¬(baseIndex j).val<141 := by simp [baseIndex]
  have h2 : (baseIndex j).val<147 := by simp [baseIndex]; omega
  simp [sourceValues,hn,h1,h2,baseIndex,Fin.ofNat,Nat.add_sub_cancel_left,Nat.mod_eq_of_lt j.isLt]

theorem source_core (j : Fin 352) :
    sourceValues (coreIndex j)=
      normalizedTuple (freeSlot j).1 (freeSlot j).2.1 (freeSlot j).2.2-
        C (coreMark (freeSlot j).1 (freeSlot j).2.1 (freeSlot j).2.2) := by
  have hn := Archive.SixthLine.core_retained j
  have h1 : ¬(coreIndex j).val<141 := by simp [coreIndex]
  have h2 : ¬(coreIndex j).val<147 := by simp [coreIndex]
  simp [sourceValues,hn,h1,h2,coreIndex,Fin.ofNat,Nat.add_sub_cancel_left,Nat.mod_eq_of_lt j.isLt]

theorem source_zero (i : Source) : constantCoeff (sourceValues i)=0 := by
  unfold sourceValues
  split_ifs <;> simp [normalizedBase_mark,normalizedTuple_mark]

def flatValues (i : Archive.SixthLine.Reduced ⊕ Unit) : S :=
  sourceValues (Archive.SixthLine.indexEquiv.symm i)

theorem flatValues_zero (i : Archive.SixthLine.Reduced ⊕ Unit) :
    constantCoeff (flatValues i)=0 := source_zero _

def forwardFlat : SL →+* S :=
  (substAlgHom (hasSubst_of_constantCoeff_zero flatValues_zero)).toRingHom

def forward : Z →+* S := forwardFlat.comp Archive.SeriesCurry.oneVariable.toRingHom

theorem forwardFlat_C (q : Rat) : forwardFlat (C q)=C q := by simp [forwardFlat]

theorem forwardFlat_X (i : Source) :
    forwardFlat (X (Archive.SixthLine.indexEquiv i))=sourceValues i := by
  rw [forwardFlat,substAlgHom_X]
  simp [flatValues]

theorem forwardFlat_mark (x : SL) : constantCoeff (forwardFlat x)=constantCoeff x := by
  let q := constantCoeff x
  have hz : constantCoeff (x-C q)=0 := by simp [q]
  have h := constantCoeff_subst_eq_zero
    (hasSubst_of_constantCoeff_zero flatValues_zero) flatValues_zero hz
  change constantCoeff (forwardFlat (x-C q))=0 at h
  rw [map_sub,forwardFlat_C,map_sub,constantCoeff_C,sub_eq_zero] at h
  exact h

theorem forwardFlat_reflect_unit (x : SL) (h : IsUnit (forwardFlat x)) : IsUnit x := by
  apply isUnit_iff_constantCoeff.mpr
  rw [←forwardFlat_mark x]
  exact isUnit_iff_constantCoeff.mp h

theorem flatten_X (j : Archive.SixthLine.Reduced) :
    Archive.SeriesCurry.oneVariable (PowerSeries.C (X j : Archive.SixthLine.K))=
      (X (Sum.inl j) : SL) := by
  ext k
  change coeff k (Archive.SeriesCurry.flatten (PowerSeries.C (X j : Archive.SixthLine.K)))=_
  rw [Archive.SeriesCurry.coeff_flatten]
  have he : Archive.SeriesCurry.split k=(Finsupp.single j 1,0) ↔
      k=Finsupp.single (Sum.inl j) 1 := by
    constructor
    · intro h
      rw [←Archive.SeriesCurry.join_split k,h,Archive.SeriesCurry.join_single_left]
    · intro h
      rw [h,←Archive.SeriesCurry.join_single_left,Archive.SeriesCurry.split_join]
  rw [show PowerSeries.C (X j : Archive.SixthLine.K)=
    (MvPowerSeries.C (X j : Archive.SixthLine.K) : Z) from rfl]
  by_cases h : (Archive.SeriesCurry.split k).2=0
  · have hh : (Archive.SeriesCurry.split k).1=Finsupp.single j 1 ↔
        k=Finsupp.single (Sum.inl j) 1 := by
      rw [←he,Prod.ext_iff]
      simp [h]
    simp [MvPowerSeries.coeff_C,MvPowerSeries.coeff_X,h,hh,eq_comm]
  · have hn : k≠Finsupp.single (Sum.inl j) 1 := by
      intro hk
      exact h (congrArg Prod.snd (he.mpr hk))
    simp [MvPowerSeries.coeff_C,MvPowerSeries.coeff_X,h,hn,eq_comm]

theorem forward_C (q : Rat) : forward (Archive.SixthLine.scalarC q)=C q := by
  change forwardFlat (Archive.SeriesCurry.oneVariable _)=_
  rw [Archive.SixthLine.flatten_scalar,forwardFlat_C]

theorem forward_initialCoordinate (i : Source) (hi : i≠Archive.SixthLine.cut) :
    forward (PowerSeries.C (Archive.SixthLine.initialCoordinate i))=sourceValues i := by
  change forwardFlat (Archive.SeriesCurry.oneVariable _)=_
  rw [Archive.SixthLine.initialCoordinate,if_neg hi,flatten_X,
    ←Archive.SixthLine.retained_eq i hi,forwardFlat_X]

theorem forward_initialBase (j : Fin 6) :
    forward (PowerSeries.C (Archive.SixthLine.initialBase j))=normalizedBase rawContext j := by
  by_cases hj : j=2
  · subst j
    rw [Archive.SixthLine.initialBase_cut,normalizedBase_cut,map_one,map_one]
  · rw [Archive.SixthLine.initialBase,map_add,map_add,map_one,map_one,
      forward_initialCoordinate _ (Archive.SixthLine.base_retained j hj),source_base j hj]
    ring

theorem forward_initialCore (s : Fin 16) (m : Fin 3) (i : Fin 8) :
    forward (PowerSeries.C (Archive.SixthLine.initialCore s m i))=normalizedTuple s m i := by
  by_cases hf : ∃ j : Fin 352,freeSlot j=(s,m,i)
  · obtain ⟨j,hj⟩ := hf
    have he := Archive.SixthLine.initialCore_free j
    rw [hj] at he
    rw [he,map_add,map_add,show PowerSeries.C (C (coreMark s m i))=
      Archive.SixthLine.scalarC (coreMark s m i) from rfl,forward_C,
      forward_initialCoordinate _ (Archive.SixthLine.core_retained j),source_core,hj]
    ring
  · have h := (not_congr (Archive.SixthLine.free_coverage s m i)).mp hf
    push_neg at h
    obtain ⟨hm,hi⟩ := h
    subst i
    rw [Archive.SixthLine.initialCore_anchor _ _ hm]
    change forward (Archive.SixthLine.scalarC _)=_
    rw [forward_C]
    fin_cases m
    · exact (forwardRestore.anchor0 s).symm
    · exact (forwardRestore.anchor1 s).symm
    · exact (hm rfl).elim

end
end Brent.Paper2.Geometry.MovingCoreSlice
