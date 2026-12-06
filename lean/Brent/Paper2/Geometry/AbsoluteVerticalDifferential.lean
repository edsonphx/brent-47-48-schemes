import Brent.Paper2.Geometry.AbsoluteBaseDifferential
import Brent.Paper2.Geometry.AbsoluteRankSeparation
import Brent.Paper2.Residual.RelativeVerticalRank

/-! Regular absolute output series and recovery of the three actual
vertical differential observables by a *fixed rational* inverse
frame. The recovered observables are linear polynomials in the raw
receiver coordinates, rather than functions of the auxiliary
reference parameter. -/
namespace Brent.Paper2.Geometry.AbsoluteVerticalDifferential
open MvPowerSeries Brent.Formal
open Nonlinear Residual RelativeTransport RelativeFrame
open RelativeSourceSubstitution (Source K ctx baseMap)
open RelativeSourceJets
open AbsoluteRawDescent AbsoluteGraphDescent AbsoluteDivisorBinding
open AbsoluteRankSeparation (redoMatrix redo_matrix tensorColumns_unit)
open scoped BigOperators
noncomputable section

def relative (g : Fin 2) : Full (R:=Source) :=
  fun i j => RegularAt.lift ctx (RelativeFrameAt.slices_regular g i
    (colPair j).1 (colPair j).2)

theorem relative_field (g : Fin 2) :
    (relative g).map ctx.emb=full (RelativeFrameAt.slices g) := by
  ext i j
  exact RegularAt.lift_emb ctx _

def rawSeries (g : Fin 2) : Full (R:=Source) :=
  descend (P.map baseMap) (I.map baseMap) (F.map baseMap)
    (baseMap ∘ AbsoluteDivisorBinding.D) (G.map baseMap) (relative g)

def baseSeries (i : Core.Base) : Source := baseMap (bases i)
def entrySeries (p : AbsoluteAggregates.AggregateIndex) : Source :=
  rawSeries p.1 p.2.1 (pairCol (p.2.2.1,p.2.2.2))

def seriesMap : AbsoluteAggregates.P →ₐ[Rat] Source :=
  AbsoluteAggregates.evaluation baseSeries entrySeries

theorem reference_map : RelativeGraphSource.fieldMap.comp RelativeTarget.ctx.emb=
    ctx.emb.comp baseMap := by
  ext x
  exact RelativeGraphSource.fieldMap_base x

theorem rawSeries_field (g : Fin 2) :
    (rawSeries g).map ctx.emb=
      raw RelativeGraphSource.referenceBase.A RelativeGraphSource.referenceBase.T
        RelativeGraphSource.referenceBase.s RelativeGraphSource.referenceBase.r
        RelativeGraphSource.referenceBase.c
        (undoReceiver RelativeGraphSource.referenceBase (full (RelativeFrameAt.slices g))) := by
  rw [rawSeries,descend_map,relative_field]
  change descend (P.map (ctx.emb.comp baseMap)) (I.map (ctx.emb.comp baseMap))
    (F.map (ctx.emb.comp baseMap)) ((ctx.emb.comp baseMap) ∘ AbsoluteDivisorBinding.D)
    (G.map (ctx.emb.comp baseMap)) (full (RelativeFrameAt.slices g))=_
  rw [← RelativeTargetBinding.referenceBase_natural]
  exact descend_field _ _ reference_map _

theorem baseSeries_field : ctx.emb ∘ baseSeries=Bbase := by
  change (ctx.emb.comp baseMap) ∘ bases=Bbase
  rw [bases_field _ _ reference_map,RelativeTargetBinding.referenceBase_natural,
    AbsoluteSourceBinding.base_binding]

theorem entrySeries_field : ctx.emb ∘ entrySeries=Bentries := by
  funext p
  exact (congrFun (congrFun (rawSeries_field p.1) p.2.1)
    (pairCol (p.2.2.1,p.2.2.2))).trans (AbsoluteSourceBinding.aggregate_binding p)

theorem seriesMap_field : ctx.emb.comp seriesMap.toRingHom=Bmap.toRingHom := by
  let e : Source →ₐ[Rat] K := IsScalarTower.toAlgHom Rat Source K
  change (e.comp seriesMap).toRingHom=_
  unfold seriesMap Bmap
  rw [AbsoluteAggregates.evaluation_natural]
  exact congrArg AlgHom.toRingHom
    (congrArg₂ AbsoluteAggregates.evaluation baseSeries_field entrySeries_field)

theorem kernel_eq : RingHom.ker seriesMap.toRingHom=Bideal := by
  ext p
  change seriesMap p=0 ↔ Bmap p=0
  have h := DFunLike.congr_fun seriesMap_field p
  change ctx.emb (seriesMap p)=Bmap p at h
  rw [← h,← map_zero ctx.emb,ctx.inj.eq_iff]

/-- All five coefficient arrays are evaluated at the same reference
anchor. -/
def P0 := P.map constantCoeff
def I0 := I.map constantCoeff
def F0 := F.map constantCoeff
def D0 := constantCoeff ∘ AbsoluteDivisorBinding.D
def G0 := G.map constantCoeff
local notation "b₀" => Receiving.anchorBase
def moduli0 := OriginalFrames.graphModuli b₀.A b₀.T b₀.s b₀.r b₀.c

theorem P0_eq : P0=graphMatrix b₀ := Matrix.ext fun i j =>
  RegularAt.lift_mark RelativeTarget.ctx (graph_regular i j)
theorem I0_eq : I0=Receiving.inv (lowerGraph b₀) := Matrix.ext fun i j =>
  RegularAt.lift_mark RelativeTarget.ctx (inverse_regular i j)
theorem F0_eq : F0=OriginalFrames.frame0 moduli0 := Matrix.ext fun i j =>
  RegularAt.lift_mark RelativeTarget.ctx (frame0_regular i j)
theorem D0_eq : D0=weight b₀.A b₀.T b₀.s b₀.r b₀.c := funext fun i =>
  RegularAt.lift_mark RelativeTarget.ctx (weight_regular i)
theorem G0_eq : G0=rightFrame moduli0 := Matrix.ext fun i j =>
  RegularAt.lift_mark RelativeTarget.ctx (right_regular i j)

def Funit : (Matrix (Fin 8) (Fin 8) Rat)ˣ :=
  ((Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr AbsoluteRankSeparation.anchor_frame_units.1)).unit
theorem Funit_val : (Funit : Matrix (Fin 8) (Fin 8) Rat)=F0 := by
  rw [F0_eq]
  exact IsUnit.unit_spec _

def rightUnit : (Matrix (Fin 64) (Fin 64) Rat)ˣ :=
  (show IsUnit (rightFrame moduli0) by
    apply tensorColumns_unit
    · apply (Matrix.isUnit_iff_isUnit_det _).mpr
      rw [Matrix.det_transpose]
      exact isUnit_iff_ne_zero.mpr AbsoluteRankSeparation.anchor_frame_units.2.1
    · apply (Matrix.isUnit_iff_isUnit_det _).mpr
      rw [Matrix.det_transpose]
      exact isUnit_iff_ne_zero.mpr AbsoluteRankSeparation.anchor_frame_units.2.2).unit
theorem rightUnit_val : (rightUnit : Matrix (Fin 64) (Fin 64) Rat)=G0 := by
  rw [G0_eq]
  exact IsUnit.unit_spec _

theorem D0_ne (j : Fin 64) : D0 j≠0 := by
  rw [D0_eq]
  exact (by decide : ∀ j : Fin 64,weight b₀.A b₀.T b₀.s b₀.r b₀.c j≠0) j

def inverseWeight : Matrix (Fin 64) (Fin 64) Rat :=
  Matrix.diagonal (fun j => (D0 j)⁻¹)

theorem weight_cancel : Matrix.diagonal D0*inverseWeight=1 := by
  ext i j
  by_cases h : i=j
  · subst j; simp [inverseWeight,Matrix.diagonal_mul,Matrix.one_apply,D0_ne]
  · simp [inverseWeight,Matrix.diagonal_mul,Matrix.one_apply,h]

def Bunit : (RelativeFrame.M (K:=Rat))ˣ :=
  ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
    lowerGraph_anchor_nonzero)).unit

theorem Bunit_val : (Bunit : RelativeFrame.M (K:=Rat))=lowerGraph b₀ :=
  IsUnit.unit_spec _

theorem I0_inv : I0=(↑Bunit⁻¹ : RelativeFrame.M (K:=Rat)) := by
  rw [I0_eq]
  apply Receiving.inv_of_left
  rw [← Bunit_val,Units.inv_mul]

def leftRecover : Matrix (Fin 8) (Fin 8) Rat :=
  (sliceMatrix*redoMatrix P0 (Bunit : RelativeFrame.M (K:=Rat)))*
    (↑Funit⁻¹ : Matrix (Fin 8) (Fin 8) Rat)
def rightRecover : Matrix (Fin 64) (Fin 64) Rat :=
  (↑rightUnit⁻¹ : Matrix (Fin 64) (Fin 64) Rat)*inverseWeight

def recover {R : Type*} [CommRing R] (f : Rat →+* R) (T : Full (R:=R)) :
    Full (R:=R) := leftRecover.map f*T*rightRecover.map f

theorem recover_map {R S : Type*} [CommRing R] [CommRing S]
    (f : Rat →+* R) (g : R →+* S) (T : Full (R:=R)) :
    (recover f T).map g=recover (g.comp f) (T.map g) := by
  simp [recover,Matrix.map_mul,Matrix.map_map]

theorem recover_descend (T : Full (R:=Rat)) :
    recover (RingHom.id Rat) (descend P0 I0 F0 D0 G0 T)=T := by
  have hundo : stack (firstHalf (unchange T)+P0*(I0*secondHalf (unchange T)))
      (I0*secondHalf (unchange T))=undo P0 Bunit (unchange T) := by
    rw [I0_inv]
    simp [undo,top,bottom,upperRight,lowerRight,Matrix.mul_assoc]
  rw [descend,hundo]
  change (sliceMatrix*redoMatrix P0 (Bunit : RelativeFrame.M (K:=Rat))*
      (↑Funit⁻¹ : Matrix (Fin 8) (Fin 8) Rat))*
      (F0*(undo P0 Bunit (unchange T)*Matrix.diagonal D0)*G0)*
      ((↑rightUnit⁻¹ : Matrix (Fin 64) (Fin 64) Rat)*inverseWeight)=T
  rw [← Funit_val,← rightUnit_val]
  calc
    _ = sliceMatrix*(redoMatrix P0 (Bunit : RelativeFrame.M (K:=Rat))*
        undo P0 Bunit (unchange T)) := by
      simp only [Matrix.mul_assoc,← Matrix.mul_assoc
        (↑Funit⁻¹ : Matrix (Fin 8) (Fin 8) Rat) (Funit : Matrix (Fin 8) (Fin 8) Rat)]
      rw [Units.inv_mul,Matrix.one_mul]
      simp only [← Matrix.mul_assoc (rightUnit : Matrix (Fin 64) (Fin 64) Rat)
        (↑rightUnit⁻¹ : Matrix (Fin 64) (Fin 64) Rat)]
      rw [Units.mul_inv,Matrix.one_mul,weight_cancel,Matrix.mul_one]
    _ = T := by rw [← redo_matrix,redo_undo,← RelativeTransport.change,change_unchange]

abbrev Dual := DualNumber Rat
def inl : Rat →+* Dual := algebraMap Rat Dual
def sndMatrix {m n : Type*} (T : Matrix m n Dual) : Matrix m n Rat :=
  fun i j => (T i j).snd

theorem snd_add {m n : Type*} (A B : Matrix m n Dual) :
    sndMatrix (A+B)=sndMatrix A+sndMatrix B := by
  ext i j; rfl

theorem snd_left {m n p : Type*} [Fintype n]
    (A : Matrix m n Rat) (B : Matrix n p Dual) :
    sndMatrix (A.map inl*B)=A*sndMatrix B := by
  ext i j
  simp [sndMatrix,Matrix.mul_apply,DualNumber.snd_mul,inl]

theorem snd_right {m n p : Type*} [Fintype n]
    (A : Matrix m n Dual) (B : Matrix n p Rat) :
    sndMatrix (A*B.map inl)=sndMatrix A*B := by
  ext i j
  simp [sndMatrix,Matrix.mul_apply,DualNumber.snd_mul,inl]

theorem snd_descend (T : Full (R:=Dual)) :
    sndMatrix (descend (P0.map inl) (I0.map inl) (F0.map inl)
      (inl ∘ D0) (G0.map inl) T)=descend P0 I0 F0 D0 G0 (sndMatrix T) := by
  have hu : sndMatrix (unchange T)=unchange (sndMatrix T) := by
    ext i j
    by_cases h : i=6 <;> simp [sndMatrix,unchange,h,DualNumber.snd_mul]
  have hd : Matrix.diagonal (inl ∘ D0)=(Matrix.diagonal D0).map inl := by
    ext i j
    by_cases h : i=j <;> simp [Matrix.diagonal_apply,h]
  have hs (A B : Half (R:=Dual)) :
      sndMatrix (stack A B)=stack (sndMatrix A) (sndMatrix B) := by
    ext i j
    unfold stack sndMatrix
    split <;> rfl
  unfold descend
  dsimp only
  rw [hd,snd_right,snd_left,snd_right,hs,snd_add,snd_left,snd_left,snd_left]
  change _=F0*(stack (firstHalf (unchange (sndMatrix T))+
      P0*(I0*secondHalf (unchange (sndMatrix T))))
      (I0*secondHalf (unchange (sndMatrix T)))*Matrix.diagonal D0)*G0
  rw [show sndMatrix (firstHalf (unchange T))=firstHalf (sndMatrix (unchange T)) from rfl,
    show sndMatrix (secondHalf (unchange T))=secondHalf (sndMatrix (unchange T)) from rfl,hu]

theorem rawSeries_jet (j : Fin 3) :
    (rawSeries 0).map (jet j)=descend (P0.map inl) (I0.map inl) (F0.map inl)
      (inl ∘ D0) (G0.map inl) ((relative 0).map (jet j)) := by
  rw [rawSeries,descend_map]
  have h : (jet j).comp baseMap=inl.comp constantCoeff := by
    ext x
    exact baseMap_jet j x
  simp only [Matrix.map_map]
  rw [show (fun x => jet j (baseMap x))=(inl ∘ constantCoeff) from
    funext (baseMap_jet j)]
  rfl

def variables : Full (R:=AbsoluteAggregates.P) :=
  fun i j => MvPolynomial.X (Sum.inr (0,i,(colPair j).1,(colPair j).2))

def verticalPolynomial (i : Fin 3) : AbsoluteAggregates.P :=
  let n := ActualAnchor.verticalRows i
  recover MvPolynomial.C variables (Fin.ofNat 8 (n.val/64))
    (pairCol (Fin.ofNat 8 (n.val/8),Fin.ofNat 8 n.val))

theorem variables_eval : variables.map seriesMap.toRingHom=rawSeries 0 := by
  ext i j
  change seriesMap (MvPolynomial.X (Sum.inr (0,i,(colPair j).1,(colPair j).2)))=_
  simp [seriesMap,AbsoluteAggregates.evaluation,AbsoluteAggregates.outputs,
    entrySeries,pairCol_colPair]

theorem vertical_eval (i : Fin 3) :
    seriesMap (verticalPolynomial i)=
      let n := ActualAnchor.verticalRows i
      recover (C : Rat →+* Source) (rawSeries 0) (Fin.ofNat 8 (n.val/64))
        (pairCol (Fin.ofNat 8 (n.val/8),Fin.ofNat 8 n.val)) := by
  have h := recover_map MvPolynomial.C seriesMap.toRingHom variables
  rw [variables_eval] at h
  have hc : seriesMap.toRingHom.comp MvPolynomial.C=(C : Rat →+* Source) := by
    ext q
    exact seriesMap.commutes q
  rw [hc] at h
  exact congrFun (congrFun h _) _

theorem recover_vertical_jet (j : Fin 3) :
    sndMatrix ((recover (C : Rat →+* Source) (rawSeries 0)).map (jet j))=
      sndMatrix ((relative 0).map (jet j)) := by
  rw [recover_map]
  have hc : (jet j).comp (C : Rat →+* Source)=inl := by
    ext q
    exact jet_C j q
  rw [hc,rawSeries_jet]
  unfold recover
  rw [snd_right,snd_left,snd_descend]
  exact recover_descend _

/-- The three certified physical derivatives belong to the absolute
image algebra: their representatives are explicit rational linear
polynomials in the raw coordinates. -/
theorem vertical_first (i j : Fin 3) :
    first j (seriesMap (verticalPolynomial i))=physicalJac i j := by
  rw [vertical_eval]
  let n := ActualAnchor.verticalRows i
  have h := congrFun (congrFun (recover_vertical_jet j)
    (Fin.ofNat 8 (n.val/64))) (pairCol (Fin.ofNat 8 (n.val/8),Fin.ofNat 8 n.val))
  change _=first j (observation i) at h
  simp only [sndMatrix,Matrix.map_apply,relative,colPair_pairCol] at h
  exact h

theorem vertical_det_unit :
    IsUnit (Matrix.of (fun i j : Fin 3 => first j
      (seriesMap (verticalPolynomial i)))).det := by
  have h : (Matrix.of (fun i j : Fin 3 => first j
      (seriesMap (verticalPolynomial i))))=physicalJac := Matrix.ext vertical_first
  rw [h]
  exact RelativeVerticalRank.actual_vertical_unit

end
end Brent.Paper2.Geometry.AbsoluteVerticalDifferential
