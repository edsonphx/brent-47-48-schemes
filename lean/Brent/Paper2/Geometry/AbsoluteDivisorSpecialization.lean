import Brent.Paper2.Geometry.AbsoluteDivisorBinding
import Brent.Paper2.Residual.RelativeSourceJets

/-! Specialize the actual absolute transverse coordinates on the compatible
divisor.  The only remaining inputs are the physical commutation theorem
and the actual vertical differential; neither is replaced by an assertion
about the desired image ideals. -/
namespace Brent.Paper2.Geometry.AbsoluteDivisorSpecialization

open MvPowerSeries
open Nonlinear Residual
open RelativeTransport (Full full)
open AbsoluteRawDescent AbsoluteDivisorBinding
open RelativePivotHull (Hull HullVars)
open RelativeSourceSubstitution (Source ctx)
open RelativeSourceSections

noncomputable def liftedRelative (g : Fin 2) : Full (R:=Hull) :=
  fun i j => AbsoluteAggregates.relativeEntries (g,i,(colPair j).1,(colPair j).2)

noncomputable def rawHull (g : Fin 2) : Full (R:=Hull) :=
  descend (P.map AbsoluteTransverseImage.baseMap)
    (I.map AbsoluteTransverseImage.baseMap) (F.map AbsoluteTransverseImage.baseMap)
    (AbsoluteTransverseImage.baseMap ∘ D) (G.map AbsoluteTransverseImage.baseMap)
    (liftedRelative g)

noncomputable def CseriesBase : Core.Base → Hull :=
  AbsoluteTransverseImage.baseMap ∘ bases

noncomputable def CseriesEntries : AbsoluteAggregates.AggregateIndex → Hull :=
  fun p => rawHull p.1 p.2.1 (pairCol (p.2.2.1,p.2.2.2))

noncomputable def CseriesMap : AbsoluteAggregates.P →ₐ[Rat] Hull :=
  AbsoluteAggregates.evaluation CseriesBase CseriesEntries

theorem CseriesBase_field :
    AbsoluteTransverseImage.emb ∘ CseriesBase=AbsoluteTransverseImage.Cbase := by
  exact bases_field _ _ (RingHom.ext AbsoluteTransverseImage.fieldMap_base)

theorem rawHull_field (g : Fin 2) :
    (rawHull g).map AbsoluteTransverseImage.emb=
      raw AbsoluteTransverseImage.referenceBase.A AbsoluteTransverseImage.referenceBase.T
        AbsoluteTransverseImage.referenceBase.s AbsoluteTransverseImage.referenceBase.r
        AbsoluteTransverseImage.referenceBase.c (AbsoluteTransverseImage.Cphysical g) := by
  rw [rawHull,descend_map]
  exact descend_field _ _ (RingHom.ext AbsoluteTransverseImage.fieldMap_base) _

theorem CseriesEntries_field :
    AbsoluteTransverseImage.emb ∘ CseriesEntries=AbsoluteTransverseImage.Centries := by
  funext p
  exact congrFun (congrFun (rawHull_field p.1) p.2.1)
    (pairCol (p.2.2.1,p.2.2.2))

theorem CseriesMap_field :
    AbsoluteTransverseImage.emb.comp CseriesMap.toRingHom=
      AbsoluteTransverseImage.Cmap.toRingHom := by
  let e : Hull →ₐ[Rat] AbsoluteTransverseImage.K :=
    IsScalarTower.toAlgHom Rat Hull AbsoluteTransverseImage.K
  change (e.comp CseriesMap).toRingHom=_
  unfold CseriesMap AbsoluteTransverseImage.Cmap
  rw [AbsoluteAggregates.evaluation_natural]
  exact congrArg AlgHom.toRingHom
    (congrArg₂ AbsoluteAggregates.evaluation CseriesBase_field CseriesEntries_field)

noncomputable def sourceSpec (s : RelativeDivisor.CompatibleSource) : Hull →+* Source :=
  (iso s).toRingHom.comp RelativePivotHull.divisor

theorem sourceSpec_baseMap (p : RelativeCenteredPair.RegularPair ctx)
    (s : RelativeDivisor.CompatibleSource) (hs : s.a=RelativeSourceSubstitution.a p) :
    (sourceSpec s).comp AbsoluteTransverseImage.baseMap=RelativeSourceSubstitution.baseMap := by
  ext x
  have h := section_reference_baseMap p s hs (fun _ => 0) (by simp) x
  change sectionMap s (fun _ => 0) (RelativeSourceSubstitution.baseMap x)=
    AbsoluteTransverseImage.baseMap x at h
  change iso s (RelativePivotHull.divisor (AbsoluteTransverseImage.baseMap x))=_
  rw [← h,section_restrict,RingEquiv.apply_symm_apply]

theorem sourceSpec_relative (p : RelativeCenteredPair.RegularPair ctx)
    (s : RelativeDivisor.CompatibleSource) (hs : s.a=RelativeSourceSubstitution.a p)
    (g : Fin 2) :
    (liftedRelative g).map (ctx.emb.comp (sourceSpec s))=full (p.T g) := by
  ext i j
  let a := (colPair j).1
  let b := (colPair j).2
  let z := RelativePairChart.pair C RelativeAugmentedChart.x g i a b
  change ctx.emb (iso s (RelativePivotHull.divisor (RelativeTarget.solution z)))=p.T g i a b
  rw [source_pullback,hs]
  exact congrFun (congrFun (RelativeSourceSubstitution.pair_physical p g i) a) b

theorem rawHull_source (p : RelativeCenteredPair.RegularPair ctx)
    (s : RelativeDivisor.CompatibleSource) (hs : s.a=RelativeSourceSubstitution.a p)
    (g : Fin 2) :
    (rawHull g).map (ctx.emb.comp (sourceSpec s))=
      raw RelativeGraphSource.referenceBase.A RelativeGraphSource.referenceBase.T
        RelativeGraphSource.referenceBase.s RelativeGraphSource.referenceBase.r
        RelativeGraphSource.referenceBase.c
        (undoReceiver RelativeGraphSource.referenceBase (full (p.T g))) := by
  rw [rawHull,descend_map,sourceSpec_relative p s hs]
  have h := sourceSpec_baseMap p s hs
  have he : (ctx.emb.comp (sourceSpec s)).comp AbsoluteTransverseImage.baseMap=
      ctx.emb.comp RelativeSourceSubstitution.baseMap := by
    rw [RingHom.comp_assoc,h]
  change descend (P.map ((ctx.emb.comp (sourceSpec s)).comp AbsoluteTransverseImage.baseMap))
    (I.map ((ctx.emb.comp (sourceSpec s)).comp AbsoluteTransverseImage.baseMap))
    (F.map ((ctx.emb.comp (sourceSpec s)).comp AbsoluteTransverseImage.baseMap))
    (((ctx.emb.comp (sourceSpec s)).comp AbsoluteTransverseImage.baseMap) ∘ D)
    (G.map ((ctx.emb.comp (sourceSpec s)).comp AbsoluteTransverseImage.baseMap))
    (full (p.T g))=_
  rw [he,← RelativeTargetBinding.referenceBase_natural]
  exact descend_field _ _ (RingHom.ext RelativeGraphSource.fieldMap_base) _

theorem bases_source (p : RelativeCenteredPair.RegularPair ctx)
    (s : RelativeDivisor.CompatibleSource) (hs : s.a=RelativeSourceSubstitution.a p) :
    (ctx.emb.comp (sourceSpec s)) ∘ CseriesBase=Bbase := by
  have h := sourceSpec_baseMap p s hs
  change ((ctx.emb.comp (sourceSpec s)).comp AbsoluteTransverseImage.baseMap) ∘ bases=_
  rw [RingHom.comp_assoc,h,← AbsoluteSourceBinding.base_binding,
    ← RelativeTargetBinding.referenceBase_natural]
  exact bases_field _ _ (RingHom.ext RelativeGraphSource.fieldMap_base)

/-! The actual source specialization, with the exact two inputs of the
source-family development contributor. All 1024 entries are bound simultaneously. -/
section Actual
variable (hc : ∀ g i j,
  Commute (Receiving.aggregate RelativeReceivingRoot.actualSource RelativeReceivingRoot.actualInput g i *
    Receiving.inv (RelativeCommuteTransport.oldReference g))
    (Receiving.aggregate RelativeReceivingRoot.actualSource RelativeReceivingRoot.actualInput g j *
      Receiving.inv (RelativeCommuteTransport.oldReference g)))
variable (hv : IsUnit (verticalJac (RelativeActualPair.actualPair hc)).det)

noncomputable def actualCompatible : RelativeDivisor.CompatibleSource :=
  compatible (RelativeActualPair.actualPair hc) RelativeTargetBinding.packed_total
    RelativeFrameAt.actual_minor_zero hv

theorem actualCompatible_a :
    (actualCompatible hc hv).a=RelativeSourceSubstitution.a (RelativeActualPair.actualPair hc) := rfl

noncomputable def specialization : Hull →+* RelativeSourceSubstitution.K :=
  ctx.emb.comp (sourceSpec (actualCompatible hc hv))

theorem specialization_base :
    specialization hc hv ∘ CseriesBase=Bbase :=
  bases_source _ _ (actualCompatible_a hc hv)

theorem specialization_entries :
    specialization hc hv ∘ CseriesEntries=Bentries := by
  funext p
  have h := rawHull_source (RelativeActualPair.actualPair hc)
    (actualCompatible hc hv) (actualCompatible_a hc hv) p.1
  exact (congrFun (congrFun h p.2.1) (pairCol (p.2.2.1,p.2.2.2))).trans
    (AbsoluteSourceBinding.aggregate_binding p)

theorem specialization_constants (q : Rat) :
    specialization hc hv (algebraMap Rat Hull q)=algebraMap Rat RelativeSourceSubstitution.K q := by
  change ctx.emb (iso (actualCompatible hc hv)
    (RelativePivotHull.divisor (C q)))=_
  rw [show RelativePivotHull.divisor (C q)=C q by
    simp [RelativePivotHull.divisor,Ambient.NormalSlice.restrict]]
  change ctx.emb (RelativeDivisor.freeMap (actualCompatible hc hv) (C q))=_
  rw [show RelativeDivisor.freeMap (actualCompatible hc hv) (C q)=C q by
    simp [RelativeDivisor.freeMap]]
  exact IsScalarTower.algebraMap_apply Rat Source _ q |>.symm

noncomputable def specializationAlg : Hull →ₐ[Rat] RelativeSourceSubstitution.K :=
  { specialization hc hv with commutes' := specialization_constants hc hv }

theorem specialization_evaluation :
    (specializationAlg hc hv).comp CseriesMap=Bmap := by
  unfold CseriesMap Bmap
  rw [AbsoluteAggregates.evaluation_natural]
  exact congrArg₂ AbsoluteAggregates.evaluation
    (specialization_base hc hv) (specialization_entries hc hv)

/-- Inclusion of the actual prime kernels, not of auxiliary formal
ideals. The transverse identities are not needed for this specialization. -/
theorem absolute_inclusion : AbsoluteTransverseImage.Cideal≤Bideal := by
  intro p hp
  change AbsoluteTransverseImage.Cmap p=0 at hp
  change Bmap p=0
  have hz : CseriesMap p=0 := by
    apply AbsoluteTransverseImage.emb_injective
    have h := DFunLike.congr_fun CseriesMap_field p
    simpa [hp] using h
  rw [← specialization_evaluation hc hv]
  change specialization hc hv (CseriesMap p)=0
  rw [hz,map_zero]

end Actual
end Brent.Paper2.Geometry.AbsoluteDivisorSpecialization
