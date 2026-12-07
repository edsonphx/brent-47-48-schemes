import Brent.Paper2.Geometry.AbsoluteRawDescent
import Brent.Paper2.Residual.RelativePivotHull

/-! The actual transverse image is evaluated on the ten-variable
pivot hull, with the six reference parameters embedded as the
first six independent variables. The reference fraction field
is embedded, not specialized through a map of fraction fields
at a vanishing parameter. -/
namespace Brent.Paper2.Geometry.AbsoluteTransverseImage
open MvPowerSeries Brent.Formal
open Residual Nonlinear
open RelativePivotHull (Hull HullVars)
open AbsoluteRawDescent
open RelativeTransport (Full)
open RegularAt

abbrev K := FractionRing Hull

noncomputable def baseIn (i : Fin 6) : Hull :=
  X (Sum.inl (Sum.inl i))

theorem baseIn_zero (i : Fin 6) : constantCoeff (baseIn i)=0 :=
  constantCoeff_X _

noncomputable def baseMap : RelativeTarget.BaseRing →+* Hull :=
  (substAlgHom (hasSubst_of_constantCoeff_zero baseIn_zero)).toRingHom

noncomputable def retractVars : HullVars → RelativeTarget.BaseRing
  | Sum.inl (Sum.inl i) => X i
  | _ => 0

theorem retract_zero (i : HullVars) : constantCoeff (retractVars i)=0 := by
  rcases i with (i|i)|i <;> simp [retractVars]

noncomputable def retract : Hull →+* RelativeTarget.BaseRing :=
  (substAlgHom (hasSubst_of_constantCoeff_zero retract_zero)).toRingHom

theorem retract_baseMap (p : RelativeTarget.BaseRing) : retract (baseMap p)=p := by
  change subst retractVars (subst baseIn p)=p
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero baseIn_zero)
    (hasSubst_of_constantCoeff_zero retract_zero)]
  have he : (fun i : Fin 6 => subst retractVars (baseIn i))=
      (X : Fin 6 → RelativeTarget.BaseRing) := by
    funext i
    exact substAlgHom_X (hasSubst_of_constantCoeff_zero retract_zero) _
  rw [he,subst_self,id_eq]

theorem baseMap_injective : Function.Injective baseMap :=
  Function.LeftInverse.injective retract_baseMap

noncomputable def emb : Hull →+* K := algebraMap Hull K

theorem emb_injective : Function.Injective emb := IsFractionRing.injective Hull K

noncomputable def fieldMap : RelativeTarget.K →+* K :=
  IsFractionRing.lift (emb_injective.comp baseMap_injective)

theorem fieldMap_base (p : RelativeTarget.BaseRing) :
    fieldMap (RelativeTarget.ctx.emb p)=emb (baseMap p) :=
  IsFractionRing.lift_algebraMap (emb_injective.comp baseMap_injective) p

noncomputable def referenceBase : Receiving.GraphBase K :=
  ⟨fieldMap RelativeTarget.base.A,fieldMap RelativeTarget.base.T,
    fieldMap RelativeTarget.base.s,fieldMap RelativeTarget.base.r,
    fieldMap RelativeTarget.base.z,fieldMap RelativeTarget.base.y⟩

theorem reference_c :
    referenceBase.c=fieldMap RelativeTarget.base.c := by
  simp [referenceBase,Receiving.GraphBase.c,ActualGraph.cgraph,ActualGraph.g0,
    ActualGraph.g1,ActualGraph.q,ActualGraph.κbase,ActualGraph.pencil,map_div₀]

theorem solution_baseIn (i : Fin 6) :
    RelativeTarget.solution (RelativeTarget.baseIn i)=baseIn i := by
  exact RelativePivotHull.solution_free RelativeTarget.target
    RelativeTarget.target_mark RelativeTarget.target_normal (Sum.inl i)

noncomputable def relative (g : Fin 2) : Full (R:=K) :=
  fun i j => emb (AbsoluteAggregates.relativeEntries
    (g,i,(colPair j).1,(colPair j).2))

theorem relative_minor :
    Geometry.ActualReceiverMinor.minor (relative 0)≠0 := by
  intro h
  apply AbsoluteAggregates.relative_minor_nonzero
  apply emb_injective
  rw [map_zero,RingHom.map_det]
  exact h

noncomputable def Cphysical (g : Fin 2) : Full (R:=K) :=
  undoReceiver referenceBase (relative g)

noncomputable def Cbase : Core.Base → K :=
  let b := referenceBase
  OriginalFrames.graphSectionBase b.A b.T b.s b.r b.c

noncomputable def Centries : AbsoluteAggregates.AggregateIndex → K :=
  let b := referenceBase
  entries b.A b.T b.s b.r b.c Cphysical

noncomputable def Cmap : AbsoluteAggregates.P →ₐ[Rat] K :=
  AbsoluteAggregates.evaluation Cbase Centries

noncomputable def Cideal : Ideal AbsoluteAggregates.P := RingHom.ker Cmap.toRingHom

instance Cprime : Cideal.IsPrime := RingHom.ker_isPrime _

end Brent.Paper2.Geometry.AbsoluteTransverseImage
