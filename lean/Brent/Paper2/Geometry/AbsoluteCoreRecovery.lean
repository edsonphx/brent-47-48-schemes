import Brent.Paper2.Geometry.AbsoluteAnchoredFactors

/-! The recovered ordered factors give a map from the actual marked
core ring once its cleared common-total identity is established.
Strict prime contraction is proved through the actual 1029 aggregate
coordinates, rather than an independent generic family. -/
namespace Brent.Paper2.Geometry.AbsoluteCoreRecovery
open scoped BigOperators
open Core AbsoluteAggregates AbsoluteMarkedSpectra AbsoluteJointCover
open AbsoluteOrderedRecovery AbsoluteAnchoredFactors
open MvPolynomial
noncomputable section

variable {hr : Residual.ActualPhysicalClosure.ReceivingCompatible}

def q : AbsoluteAggregates.P →+* A :=
  Ideal.Quotient.mk AbsoluteTransverseImage.Cideal

def base (i : Core.Base) : A := q (X (Sum.inl i))

/-- This equation concerns the actual image quotient, with the original
section numerators and denominators, not an assumed tangent relation. -/
def TotalIdentity : Prop :=
  ∀ e : CoreEquation,
    eval₂Hom (algebraMap Rat A) base (ActualCore.data.denominator e) *
      (entry 0 e.1 e.2.1 e.2.2 + entry 1 e.1 e.2.1 e.2.2) =
      eval₂Hom (algebraMap Rat A) base (ActualCore.data.numerator e)

/-- Transport the actual base coordinates into the transverse field.
This is the same injection used by the absolute pencil proof. -/
theorem base_field (i : Core.Base) :
    AbsolutePencilCommutation.intoField (base i)=AbsoluteTransverseImage.Cbase i := by
  change AbsoluteTransverseImage.Cmap (X (Sum.inl i))=_
  simp [AbsoluteTransverseImage.Cmap,AbsoluteAggregates.evaluation,
    AbsoluteAggregates.outputs]

theorem polynomial_field (p : MvPolynomial Core.Base Rat) :
    AbsolutePencilCommutation.intoField
      (eval₂Hom (algebraMap Rat A) base p)=
    eval₂Hom (algebraMap Rat AbsoluteTransverseImage.K)
      AbsoluteTransverseImage.Cbase p := by
  have h : AbsolutePencilCommutation.intoField.comp
      (eval₂Hom (algebraMap Rat A) base)=
      eval₂Hom (algebraMap Rat AbsoluteTransverseImage.K)
        AbsoluteTransverseImage.Cbase := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply,eval₂Hom_C]
      change AbsoluteTransverseImage.Cmap (MvPolynomial.C r)=_
      exact AbsoluteTransverseImage.Cmap.commutes r
    · intro i
      simp only [RingHom.comp_apply,eval₂Hom_X']
      exact base_field i
  exact DFunLike.congr_fun h p

/-- Exact criterion for the common-total obligation, requiring no
calculation in the quotient or in the ordered root cover.
Once raw descent produces the rational field identity, injectivity
of the actual quotient embedding suffices. -/
theorem total_iff_field :
    TotalIdentity ↔ ∀ e : CoreEquation,
      eval₂Hom (algebraMap Rat AbsoluteTransverseImage.K)
        AbsoluteTransverseImage.Cbase (ActualCore.data.denominator e) *
        (AbsoluteTransverseImage.Centries (0,e)+
          AbsoluteTransverseImage.Centries (1,e)) =
      eval₂Hom (algebraMap Rat AbsoluteTransverseImage.K)
        AbsoluteTransverseImage.Cbase (ActualCore.data.numerator e) := by
  constructor
  · intro ht e
    have he := congrArg AbsolutePencilCommutation.intoField (ht e)
    simpa only [map_mul,map_add,polynomial_field,
      AbsolutePencilCommutation.entry_field] using he
  · intro ht e
    apply AbsolutePencilCommutation.intoField_injective
    simp only [map_mul,map_add,polynomial_field,
      AbsolutePencilCommutation.entry_field]
    exact ht e

variable (c : Cover hr)

def liftedBase (i : Core.Base) : c.R := c.f (base i)

theorem liftedBase_mark (i : Core.Base) :
    c.residue (liftedBase c i)=ActualCore.data.baseMark i := by
  rw [liftedBase,c.residue_base]
  simp [base,q,rho,AffinePrimeImage.imageMark,point,marked,ActualCore.data]

theorem eval_lifted (p : MvPolynomial Core.Base Rat) :
    eval₂Hom (scalar c) (liftedBase c) p =
      c.f (eval₂Hom (algebraMap Rat A) base p) := by
  have h : eval₂Hom (scalar c) (liftedBase c) =
      c.f.comp (eval₂Hom (algebraMap Rat A) base) := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp [scalar]
    · intro i
      simp [liftedBase]
  exact DFunLike.congr_fun h p

theorem lifted_total (ht : TotalIdentity) (e : CoreEquation) :
    eval₂Hom (scalar c) (liftedBase c) (ActualCore.data.denominator e) *
      (aggregate (factors c) 0 e+aggregate (factors c) 1 e) =
      eval₂Hom (scalar c) (liftedBase c) (ActualCore.data.numerator e) := by
  rw [eval_lifted,eval_lifted,aggregate_recovered,aggregate_recovered,
    ← map_add,← map_mul,ht e]

theorem reflect_nonzero (z : c.R) (hz : c.residue z≠0) : IsUnit z :=
  c.reflect z (isUnit_iff_ne_zero.mpr hz)

def pull (ht : TotalIdentity) : ActualCore.MarkedRing →+* c.R :=
  CoreAggregatePullback.pull (scalar c) (liftedBase c) (factors c)
    (factors_anchor c) (lifted_total c ht)
    c.residue (scalar_mark c) (liftedBase_mark c) (factors_mark c)
    (reflect_nonzero c)

theorem pull_poly (ht : TotalIdentity) (p : CoreAggregatePullback.CP) :
    pull c ht (algebraMap (Core.RingAtChart ActualCore.data)
      ActualCore.MarkedRing (Ideal.Quotient.mk _ p)) =
      CoreAggregatePullback.evalCore (scalar c) (liftedBase c) (factors c) p :=
  CoreAggregatePullback.pull_poly _ _ _ _ _ _ _ _ _ _ p

theorem aggregate_binding (ht : TotalIdentity) :
    (pull c ht).comp CoreAggregatePullback.aggregateToCore = c.f.comp q := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply,CoreAggregatePullback.aggregateToCore,eval₂Hom_C]
    rw [pull_poly]
    simp [CoreAggregatePullback.evalCore,scalar,q]
  · intro i
    simp only [RingHom.comp_apply,CoreAggregatePullback.aggregateToCore,eval₂Hom_X']
    rw [pull_poly]
    rcases i with i|⟨g,e⟩
    · simp [CoreAggregatePullback.aggregateCoordinates,
        CoreAggregatePullback.evalCore,CoreAggregatePullback.coordinates,liftedBase,base]
    · change CoreAggregatePullback.evalCore (scalar c) (liftedBase c) (factors c)
        (∑ s : Fin 8, Core.factor ActualCore.data (slot g s .u e.1) *
          Core.factor ActualCore.data (slot g s .v e.2.1) *
          Core.factor ActualCore.data (slot g s .w e.2.2)) =
        c.f (entry g e.1 e.2.1 e.2.2)
      simp only [map_sum,map_mul,CoreAggregatePullback.factor_eval _ _ _
        (factors_anchor c)]
      exact aggregate_recovered c g e

theorem strict_pull (ht : TotalIdentity) :
    StrictMono (PrimeSpectrum.comap (pull c ht)) := by
  intro p p' h
  apply lt_of_le_of_ne (Ideal.comap_mono h.le)
  intro he
  have he' := congrArg (PrimeSpectrum.comap CoreAggregatePullback.aggregateToCore) he
  have hcomp : (pull c ht).comp CoreAggregatePullback.aggregateToCore =
      c.f.comp q := aggregate_binding c ht
  simp only [← PrimeSpectrum.comap_comp_apply,hcomp] at he'
  have hqeq : PrimeSpectrum.comap q (PrimeSpectrum.comap c.f p)=
      PrimeSpectrum.comap q (PrimeSpectrum.comap c.f p') := by
    simpa only [PrimeSpectrum.comap_comp_apply] using he'
  have hq : Function.Injective (PrimeSpectrum.comap q) := by
    intro x y hxy
    apply PrimeSpectrum.ext
    ext a
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
    change b ∈ (PrimeSpectrum.comap q x).asIdeal ↔
      b ∈ (PrimeSpectrum.comap q y).asIdeal
    rw [hxy]
  exact (c.strict h).ne (hq hqeq)

theorem core_dimension (ht : TotalIdentity) :
    (9 : WithBot ℕ∞) ≤ ringKrullDim ActualCore.MarkedRing :=
  c.dimension.trans (Order.krullDim_le_of_strictMono _ (strict_pull c ht))

theorem core_dimension_of_total
    (hr : Residual.ActualPhysicalClosure.ReceivingCompatible)
    (ht : TotalIdentity) :
    (9 : WithBot ℕ∞) ≤ ringKrullDim ActualCore.MarkedRing := by
  obtain ⟨c⟩ := exists_cover hr
  exact core_dimension c ht

end
end Brent.Paper2.Geometry.AbsoluteCoreRecovery
