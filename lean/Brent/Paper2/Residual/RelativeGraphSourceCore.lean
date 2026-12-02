import Brent.Paper2.Nonlinear.OriginalTotal
import Brent.Paper2.Nonlinear.ReceivingAnchorCertificates
import Brent.Paper2.Residual.RelativeSourceCoordinates
import Brent.Paper2.Graph.RelativeFormalLift
import Mathlib.Tactic.LinearCombination

/-! Construct the reference and moving graph points in the SAME
nine-variable fraction field as the centered pair substitution.
The common modulus is the exact lift of the six-variable rational
expression, not a separate constant or an approximate series.
The graph equation is solved by the existing all-orders simple-root
theorem. All graph-shift denominator exclusions are proved at the
actual rational anchor and lifted through regularity. -/
namespace Brent.Paper2.Residual.RelativeGraphSource

open MvPowerSeries Nonlinear RegularAt
open RelativeSourceSubstitution (Source K ctx baseIn baseMap)
open Receiving (GraphBase)
open Graph.RelativeFormalLift (graphEquation)

noncomputable section

def retractVars : RelativeAugmentedChart.Free → RelativeTarget.BaseRing
  | Sum.inl i => X i
  | Sum.inr _ => 0

theorem retract_centered (i : RelativeAugmentedChart.Free) :
    constantCoeff (retractVars i)=0 := by
  cases i <;> simp [retractVars]

def retract : Source →+* RelativeTarget.BaseRing :=
  (substAlgHom (hasSubst_of_constantCoeff_zero retract_centered)).toRingHom

theorem retract_baseMap (p : RelativeTarget.BaseRing) :
    retract (baseMap p)=p := by
  change substAlgHom (hasSubst_of_constantCoeff_zero retract_centered)
    (substAlgHom (hasSubst_of_constantCoeff_zero
      RelativeSourceSubstitution.baseIn_zero) p)=p
  simp only [substAlgHom_apply]
  rw [subst_comp_subst_apply
    (hasSubst_of_constantCoeff_zero RelativeSourceSubstitution.baseIn_zero)
    (hasSubst_of_constantCoeff_zero retract_centered)]
  have he : (fun i : Fin 6 => subst retractVars (baseIn i))=
      (X : Fin 6 → RelativeTarget.BaseRing) := by
    funext i
    change subst retractVars (X (Sum.inl i))=X i
    rw [subst_X (hasSubst_of_constantCoeff_zero retract_centered)]
    rfl
  rw [he,subst_self,id_eq]

theorem baseMap_injective : Function.Injective baseMap :=
  Function.LeftInverse.injective retract_baseMap

theorem baseMap_mark (p : RelativeTarget.BaseRing) :
    constantCoeff (baseMap p)=constantCoeff p := by
  let q := constantCoeff p
  have hz : constantCoeff (p-C q)=0 := by simp [q]
  have hs := constantCoeff_subst_eq_zero
    (hasSubst_of_constantCoeff_zero RelativeSourceSubstitution.baseIn_zero)
    RelativeSourceSubstitution.baseIn_zero hz
  have h : constantCoeff (baseMap (p-C q))=0 := by
    change constantCoeff (substAlgHom (hasSubst_of_constantCoeff_zero
      RelativeSourceSubstitution.baseIn_zero) (p-C q))=0
    rw [substAlgHom_apply]
    exact hs
  rw [map_sub,map_sub] at h
  have hc : baseMap (C q)=C q :=
    (substAlgHom (hasSubst_of_constantCoeff_zero
      RelativeSourceSubstitution.baseIn_zero)).commutes q
  rw [hc,constantCoeff_C] at h
  exact sub_eq_zero.mp h

def fieldMap : RelativeTarget.K →+* K :=
  IsFractionRing.lift (g := ctx.emb.comp baseMap) (ctx.inj.comp baseMap_injective)

theorem fieldMap_base (p : RelativeTarget.BaseRing) :
    fieldMap (RelativeTarget.ctx.emb p)=ctx.emb (baseMap p) :=
  IsFractionRing.lift_algebraMap (g := ctx.emb.comp baseMap)
    (ctx.inj.comp baseMap_injective) p

theorem fieldMap_regular {x : RelativeTarget.K} {q : Rat}
    (h : At RelativeTarget.ctx x q) :
    At ctx (fieldMap x) q := by
  obtain ⟨p,hp,hm⟩ := h
  exact ⟨baseMap p,by rw [← hp,fieldMap_base],
    (baseMap_mark p).trans hm⟩

def referenceSeries (i : Fin 6) : Source :=
  baseMap (RelativeTarget.baseSeries i)

theorem referenceSeries_mark (i : Fin 6) :
    constantCoeff (referenceSeries i)=RelativeTarget.baseMark i := by
  rw [referenceSeries,baseMap_mark]
  simp [RelativeTarget.baseSeries]

def referenceBase : GraphBase K :=
  ⟨ctx.emb (referenceSeries 0),ctx.emb (referenceSeries 1),
    ctx.emb (referenceSeries 2),ctx.emb (referenceSeries 3),
    ctx.emb (referenceSeries 4),ctx.emb (referenceSeries 5)⟩

def commonC : Source :=
  baseMap (RegularAt.lift RelativeTarget.ctx RelativeTarget.c_regular)

theorem commonC_mark : constantCoeff commonC= -2275/5696 := by
  rw [commonC,baseMap_mark]
  change RelativeTarget.ctx.mark
      (RegularAt.lift RelativeTarget.ctx RelativeTarget.c_regular)=_
  rw [RegularAt.lift_mark,Receiving.anchor_c]

theorem reference_common_modulus : referenceBase.c=ctx.emb commonC := by
  have he := fieldMap_base
    (RegularAt.lift RelativeTarget.ctx RelativeTarget.c_regular)
  rw [RegularAt.lift_emb] at he
  change _=ctx.emb (baseMap _)
  rw [← he]
  simp only [Receiving.GraphBase.c,ActualGraph.cgraph,ActualGraph.g0,
    ActualGraph.g1,ActualGraph.q,ActualGraph.κbase,ActualGraph.pencil,
    map_div₀,map_neg,map_sub,map_add,map_mul,map_pow,map_one,map_ofNat,
    RelativeTarget.base,referenceBase,referenceSeries,fieldMap_base]

def movingZ : Source := referenceSeries 4+X (Sum.inr 0)
def rulingU : Source := C 1+X (Sum.inr 1)
def receivingA : Source := C Receiving.anchorInput.a+X (Sum.inr 2)

theorem movingZ_mark : constantCoeff movingZ= -6 := by
  simp [movingZ,referenceSeries_mark,RelativeTarget.baseMark]
theorem rulingU_mark : constantCoeff rulingU=Receiving.anchorInput.u := by
  simp [rulingU,Receiving.anchorInput]
theorem receivingA_mark : constantCoeff receivingA=Receiving.anchorInput.a := by
  simp [receivingA]

theorem movingY_exists :
    ∃ y : Source, constantCoeff y= -5/2 ∧
      (graphEquation (referenceSeries 0) (referenceSeries 1) movingZ commonC).eval y=0 :=
  Graph.RelativeFormalLift.lift _ _ _ _
    (by simpa [RelativeTarget.baseMark] using referenceSeries_mark 0)
    (by simpa [RelativeTarget.baseMark] using referenceSeries_mark 1)
    movingZ_mark commonC_mark

def movingY : Source := Classical.choose movingY_exists

theorem movingY_mark : constantCoeff movingY= -5/2 :=
  (Classical.choose_spec movingY_exists).1
theorem movingY_eq :
    (graphEquation (referenceSeries 0) (referenceSeries 1) movingZ commonC).eval movingY=0 :=
  (Classical.choose_spec movingY_exists).2

def movingBase : GraphBase K :=
  ⟨referenceBase.A,referenceBase.T,referenceBase.s,referenceBase.r,
    ctx.emb movingZ,ctx.emb movingY⟩

structure Marked (b : GraphBase K) : Prop where
  A : At ctx b.A Receiving.anchorBase.A
  T : At ctx b.T Receiving.anchorBase.T
  s : At ctx b.s Receiving.anchorBase.s
  r : At ctx b.r Receiving.anchorBase.r
  z : At ctx b.z Receiving.anchorBase.z
  y : At ctx b.y Receiving.anchorBase.y

theorem reference_marked : Marked referenceBase := by
  have h (i : Fin 6) : At ctx (ctx.emb (referenceSeries i))
      (RelativeTarget.baseMark i) :=
    ⟨referenceSeries i,rfl,referenceSeries_mark i⟩
  exact ⟨h 0,h 1,h 2,h 3,h 4,h 5⟩

theorem moving_marked : Marked movingBase :=
  ⟨reference_marked.A,reference_marked.T,reference_marked.s,
    reference_marked.r,⟨movingZ,rfl,movingZ_mark⟩,
    ⟨movingY,rfl,movingY_mark⟩⟩

theorem ne_of_regular {v : K} {q : Rat}
    (h : At ctx v q) (hn : q≠0) : v≠0 := by
  obtain ⟨x,hx,hm⟩ := h
  intro hv
  have hx0 : x=0 := ctx.inj (by rw [hx,hv,map_zero])
  apply hn
  rw [← hm,hx0,map_zero]

local macro "reg" : tactic =>
  `(tactic| (repeat' first
    | assumption
    | exact RegularAt.zero _
    | exact RegularAt.one _
    | apply RegularAt.nat
    | apply RegularAt.int
    | apply RegularAt.add
    | apply RegularAt.sub
    | apply RegularAt.neg
    | apply RegularAt.mul
    | apply RegularAt.pow
    | apply RegularAt.div
    | apply RegularAt.inv
    | decide))

theorem graphDen_regular (b : GraphBase K) (h : Marked b) :
    At ctx (ActualGraph.g1 b.A b.T b.z b.y)
      (ActualGraph.g1 Receiving.anchorBase.A Receiving.anchorBase.T
        Receiving.anchorBase.z Receiving.anchorBase.y) := by
  have hA := h.A
  have hT := h.T
  have hz := h.z
  have hy := h.y
  unfold ActualGraph.g1 ActualGraph.q ActualGraph.κbase ActualGraph.pencil
  reg

theorem graphDen_nonzero (b : GraphBase K) (h : Marked b) :
    ActualGraph.g1 b.A b.T b.z b.y≠0 :=
  ne_of_regular (graphDen_regular b h) (by
    simpa only [Receiving.anchorBase] using ActualGraph.relative_g1_ne)

theorem graph_eval_field (A T z y c : K) :
    (graphEquation A T z c).eval y=
      c*ActualGraph.g1 A T z y+ActualGraph.g0 A T z y := by
  simp [graphEquation,ActualGraph.g1,ActualGraph.g0,ActualGraph.q,
    ActualGraph.κbase,ActualGraph.pencil] <;> ring

theorem moving_common_modulus : movingBase.c=ctx.emb commonC := by
  have h := congrArg ctx.emb movingY_eq
  rw [map_zero,← Polynomial.eval_map_apply,
    Graph.RelativeFormalLift.map_graphEquation,graph_eval_field] at h
  change ctx.emb commonC*ActualGraph.g1 movingBase.A movingBase.T movingBase.z movingBase.y+
    ActualGraph.g0 movingBase.A movingBase.T movingBase.z movingBase.y=0 at h
  unfold Receiving.GraphBase.c ActualGraph.cgraph
  apply (div_eq_iff (graphDen_nonzero movingBase moving_marked)).mpr
  linear_combination -h

theorem same_modulus : referenceBase.c=movingBase.c :=
  reference_common_modulus.trans moving_common_modulus.symm

theorem w_regular (b : GraphBase K) (h : Marked b) :
    At ctx b.physical.w Receiving.anchorBase.physical.w := by
  have hA := h.A
  have hT := h.T
  have hz := h.z
  have hy := h.y
  change At ctx (4*b.A*b.T*b.y/(b.A+b.T)^2-b.z)
    (4*Receiving.anchorBase.A*Receiving.anchorBase.T*Receiving.anchorBase.y/
      (Receiving.anchorBase.A+Receiving.anchorBase.T)^2-Receiving.anchorBase.z)
  reg <;> norm_num [Receiving.anchorBase]

theorem c_regular (b : GraphBase K) (h : Marked b) :
    At ctx b.c Receiving.anchorBase.c := by
  have hA := h.A
  have hT := h.T
  have hz := h.z
  have hy := h.y
  unfold Receiving.GraphBase.c ActualGraph.cgraph ActualGraph.g0
    ActualGraph.g1 ActualGraph.q ActualGraph.κbase ActualGraph.pencil
  reg <;> norm_num [Receiving.anchorBase]

theorem G_regular (b : GraphBase K) (h : Marked b) :
    At ctx (PhysicalSource.G b.physical) (PhysicalSource.G Receiving.anchorBase.physical) := by
  have hA : At ctx b.physical.A Receiving.anchorBase.physical.A := h.A
  have hT : At ctx b.physical.T Receiving.anchorBase.physical.T := h.T
  have hz : At ctx b.physical.z Receiving.anchorBase.physical.z := h.z
  have hw := w_regular b h
  unfold PhysicalSource.G PhysicalSource.G0 PhysicalSource.k
  reg

/-- The full-field graph shift theorem has no residual denominator
assumptions at either of the two explicitly constructed graph points. -/
theorem shift_binding (b : GraphBase K) (h : Marked b) (k : Fin 4) :
    OriginalTotal.graphShift b.A b.T b.c b.z b.y k=
      OriginalTotal.shiftFromPhysical b.physical k := by
  have hA := h.A
  have hT := h.T
  have hz := h.z
  have hy := h.y
  have hw := w_regular b h
  have hc := c_regular b h
  apply OriginalTotal.graph_shift_binding
  · exact ne_of_regular hA (by norm_num [Receiving.anchorBase])
  · exact ne_of_regular hT (by norm_num [Receiving.anchorBase])
  · exact ne_of_regular (RegularAt.add ctx hA (RegularAt.one ctx))
      (by norm_num [Receiving.anchorBase])
  · exact ne_of_regular (RegularAt.sub ctx hA hT) (by norm_num [Receiving.anchorBase])
  · exact ne_of_regular (RegularAt.add ctx hA hT) (by norm_num [Receiving.anchorBase])
  · exact ne_of_regular (RegularAt.add ctx hT (RegularAt.one ctx))
      (by norm_num [Receiving.anchorBase])
  · exact ne_of_regular (RegularAt.add ctx hA (RegularAt.pow ctx hT 2))
      (by norm_num [Receiving.anchorBase])
  · exact ne_of_regular hz (by norm_num [Receiving.anchorBase])
  · exact ne_of_regular (RegularAt.add ctx hz (RegularAt.one ctx))
      (by norm_num [Receiving.anchorBase])
  · exact ne_of_regular (RegularAt.add ctx hz (RegularAt.nat ctx 2))
      (by norm_num [Receiving.anchorBase])
  · exact ne_of_regular hy (by norm_num [Receiving.anchorBase])
  · exact ne_of_regular hw (by
      norm_num [GraphBase.physical,OriginalTotal.physicalBase,Receiving.anchorBase])
  · exact ne_of_regular (RegularAt.add ctx hw hz) (by
      norm_num [GraphBase.physical,OriginalTotal.physicalBase,Receiving.anchorBase])
  · exact ne_of_regular (G_regular b h) (by
      norm_num [PhysicalSource.G,PhysicalSource.G0,PhysicalSource.k,
        GraphBase.physical,OriginalTotal.physicalBase,Receiving.anchorBase])
  · exact ne_of_regular hc (by rw [Receiving.anchor_c]; norm_num)
  · exact graphDen_nonzero b h

theorem reference_shift (k : Fin 4) :
    OriginalTotal.graphShift referenceBase.A referenceBase.T referenceBase.c
      referenceBase.z referenceBase.y k=
      OriginalTotal.shiftFromPhysical referenceBase.physical k :=
  shift_binding referenceBase reference_marked k

theorem moving_shift (k : Fin 4) :
    OriginalTotal.graphShift movingBase.A movingBase.T movingBase.c
      movingBase.z movingBase.y k=
      OriginalTotal.shiftFromPhysical movingBase.physical k :=
  shift_binding movingBase moving_marked k

end
end Brent.Paper2.Residual.RelativeGraphSource
