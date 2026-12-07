import Brent.Paper2.Geometry.AbsoluteAggregates
import Brent.Paper2.Geometry.LocalSpectralRecovery

/-! Exact marked ordered core pullback, using its actual cleared
equations and its 32 fixed anchors. Strict prime contractions on
the aggregate cover transfer to the original core local ring. -/
namespace Brent.Paper2.Geometry.CoreAggregatePullback
open Core MvPolynomial AbsoluteAggregates
open scoped BigOperators

abbrev d := ActualCore.data
abbrev CP := MvPolynomial (Core.Vars d) Rat
abbrev W := ActualCore.MarkedRing

section Pull
variable {R : Type} [CommRing R]
variable (f : Rat →+* R) (b : Core.Base → R) (v : FactorSlot → R)

noncomputable def coordinates : Core.Vars d → R :=
  Sum.elim b (fun x => v x.val)

noncomputable def evalCore : CP →+* R := eval₂Hom f (coordinates b v)

theorem factor_eval (ha : ∀ a, v (d.anchors a)=f (d.anchorValue a))
    (x : FactorSlot) : evalCore f b v (Core.factor d x)=v x := by
  classical
  by_cases hx : x ∈ Set.range d.anchors
  · rw [Core.factor,dif_pos hx]
    simp only [evalCore,eval₂Hom_C]
    rw [← ha (Classical.choose hx),Classical.choose_spec hx]
  · simp [Core.factor,hx,evalCore,coordinates]

theorem base_eval (p : MvPolynomial Core.Base Rat) :
    evalCore f b v (Core.liftBase d p)=eval₂Hom f b p := by
  have h : (evalCore f b v).comp (Core.liftBase d)=eval₂Hom f b := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [evalCore,Core.liftBase]
    · intro i; simp [evalCore,Core.liftBase,coordinates]
  exact DFunLike.congr_fun h p

theorem residual_eval (ha : ∀ a, v (d.anchors a)=f (d.anchorValue a))
    (e : CoreEquation)
    (h : eval₂Hom f b (d.denominator e)*
      (aggregate v 0 e+aggregate v 1 e)=eval₂Hom f b (d.numerator e)) :
    evalCore f b v (Core.residual d e)=0 := by
  simp only [Core.residual,map_sub,map_mul,map_sum,base_eval,factor_eval f b v ha]
  rw [← total_eq v e,h,sub_self]

variable (ha : ∀ a, v (d.anchors a)=f (d.anchorValue a))
variable (ht : ∀ e, eval₂Hom f b (d.denominator e)*
  (aggregate v 0 e+aggregate v 1 e)=eval₂Hom f b (d.numerator e))

noncomputable def quotient : Core.RingAtChart d →+* R :=
  Ideal.Quotient.lift _ (evalCore f b v) (by
    have h : Core.coreIdeal d ≤ RingHom.ker (evalCore f b v) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨e,rfl⟩
      exact residual_eval f b v ha e (ht e)
    exact fun _ hx => h hx)

variable (ρ : R →+* Rat) (hf : ∀ c,ρ (f c)=c)
variable (hb : ∀ i,ρ (b i)=d.baseMark i)
variable (hv : ∀ x,ρ (v x)=d.factorMark x)

theorem mark_quotient :
    ρ.comp (quotient f b v ha ht)=Core.evalAtMark d ActualCore.mark_solves := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro c; simp [quotient,evalCore,Core.evalAtMark,hf]
  · rintro (i|x)
    · simp [quotient,evalCore,coordinates,Core.evalAtMark,Core.marked,hb]
    · simp [quotient,evalCore,coordinates,Core.evalAtMark,Core.marked,hv]

variable (hu : ∀ z : R, ρ z≠0 → IsUnit z)

theorem denominator_unit
    (s : (RingHom.ker (Core.evalAtMark d ActualCore.mark_solves)).primeCompl) :
    IsUnit (quotient f b v ha ht s) := by
  apply hu
  rw [← RingHom.comp_apply,mark_quotient f b v ha ht ρ hf hb hv]
  exact s.2

noncomputable def pull : W →+* R :=
  IsLocalization.lift (M :=
    (RingHom.ker (Core.evalAtMark d ActualCore.mark_solves)).primeCompl)
    (denominator_unit f b v ha ht ρ hf hb hv hu)

theorem pull_poly (p : CP) :
    pull f b v ha ht ρ hf hb hv hu
      (algebraMap (Core.RingAtChart d) W (Ideal.Quotient.mk _ p))=
        evalCore f b v p := by
  rw [pull,IsLocalization.lift_eq]
  rfl

end Pull

noncomputable def aggregateCoordinates : AbsoluteAggregates.Vars → CP
  | .inl i => X (.inl i)
  | .inr (g,e) => ∑ s : Fin 8,
      Core.factor d (slot g s .u e.1)*
      Core.factor d (slot g s .v e.2.1)*
      Core.factor d (slot g s .w e.2.2)

noncomputable def aggregateToCore : AbsoluteAggregates.P →+* W :=
  ((algebraMap (Core.RingAtChart d) W).comp (Ideal.Quotient.mk _)).comp
    (eval₂Hom C aggregateCoordinates)

section Comparison
variable {R : Type} [CommRing R] [Algebra Rat R]
variable (b : Core.Base → R) (v : FactorSlot → R)
variable (ha : ∀ a,v (d.anchors a)=algebraMap Rat R (d.anchorValue a))
variable (ht : ∀ e,eval₂Hom (algebraMap Rat R) b (d.denominator e)*
  (aggregate v 0 e+aggregate v 1 e)=eval₂Hom (algebraMap Rat R) b (d.numerator e))
variable (ρ : R →+* Rat) (hf : ∀ c,ρ (algebraMap Rat R c)=c)
variable (hb : ∀ i,ρ (b i)=d.baseMark i)
variable (hv : ∀ x,ρ (v x)=d.factorMark x)
variable (hu : ∀ z : R,ρ z≠0 → IsUnit z)

theorem aggregate_binding :
    (pull (algebraMap Rat R) b v ha ht ρ hf hb hv hu).comp aggregateToCore =
      (evaluation b (fun p => aggregate v p.1 p.2)).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply,aggregateToCore,eval₂Hom_C]
    rw [pull_poly]
    simp [evalCore,evaluation]
  · intro x
    simp only [RingHom.comp_apply,aggregateToCore,eval₂Hom_X']
    rw [pull_poly]
    cases x with
    | inl i => simp [aggregateCoordinates,evalCore,coordinates,evaluation,outputs]
    | inr p =>
      rcases p with ⟨g,e⟩
      simp [aggregateCoordinates,map_sum,map_mul,factor_eval _ _ _ ha,
        evaluation,outputs,aggregate]

/-- If the aggregate coordinates distinguish the primes of the
cover, the recovered core coordinates distinguish them as well. -/
theorem core_dimension_ge
    (hs : StrictMono (PrimeSpectrum.comap
      (evaluation b (fun p => aggregate v p.1 p.2)).toRingHom)) :
    ringKrullDim R ≤ ringKrullDim W := by
  let F := pull (algebraMap Rat R) b v ha ht ρ hf hb hv hu
  have hbind : F.comp aggregateToCore =
      (evaluation b (fun p => aggregate v p.1 p.2)).toRingHom :=
    aggregate_binding b v ha ht ρ hf hb hv hu
  apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap F)
  intro p q hpq
  apply lt_of_le_of_ne (Ideal.comap_mono hpq.le)
  intro he
  have he' := congrArg (PrimeSpectrum.comap aggregateToCore) he
  rw [← PrimeSpectrum.comap_comp_apply,← PrimeSpectrum.comap_comp_apply,hbind] at he'
  exact (hs hpq).ne he'

end Comparison
end Brent.Paper2.Geometry.CoreAggregatePullback
