import Brent.Paper2.Residual.RelativeGraphSource
import Brent.Paper2.Residual.RelativeReceivingRoot

/-! Dominance of the nine-variable relative formal source over the
eight independent coordinates of the *absolute* generic graph and
receiving pencil. The proof sets the vertical graph displacement to
zero, not the ruling parameter or receiving coordinate. On this
section the actual implicit moving graph root equals the reference
root by the exact quadratic identity and its unit derivative.

Consequently no polynomial relation on (A,T,s,r,z,y,u,a) can be
introduced by selecting the formal branch at u=1. This is independent
of the receiving cubic's irreducibility. -/
namespace Brent.Paper2.Geometry.AbsoluteParameterDominance
open MvPowerSeries Nonlinear RegularAt
open Residual RelativeGraphSource
open RelativeSourceSubstitution (Source K ctx)
open Graph.RelativeFormalLift (graphEquation map_graphEquation)

abbrev Index := Fin 6 ⊕ Fin 2
abbrev Eight := MvPowerSeries Index Rat
abbrev P := MvPolynomial Index Rat
abbrev F := FractionRing P

noncomputable def keep : RelativeAugmentedChart.Free → Eight
  | .inl i => X (.inl i)
  | .inr j => if h : j.val=0 then 0
      else X (.inr ⟨j.val-1,by have := j.isLt; omega⟩)

theorem keep_centered (i : RelativeAugmentedChart.Free) :
    constantCoeff (keep i)=0 := by
  rcases i with i|j
  · simp [keep]
  · unfold keep
    split <;> simp

noncomputable def restrict : Source →+* Eight :=
  (substAlgHom (hasSubst_of_constantCoeff_zero keep_centered)).toRingHom

theorem restrict_X (i : RelativeAugmentedChart.Free) : restrict (X i)=keep i :=
  substAlgHom_X _ _

theorem restrict_C (q : Rat) : restrict (C q)=C q :=
  (substAlgHom (hasSubst_of_constantCoeff_zero keep_centered)).commutes q

theorem restrict_mark (x : Source) : constantCoeff (restrict x)=constantCoeff x := by
  let q := constantCoeff x
  have hz : constantCoeff (x-C q)=0 := by simp [q]
  have h := constantCoeff_subst_eq_zero
    (hasSubst_of_constantCoeff_zero keep_centered) keep_centered hz
  change constantCoeff (restrict (x-C q))=0 at h
  rw [map_sub,restrict_C,map_sub,constantCoeff_C,sub_eq_zero] at h
  exact h

theorem referenceSeries_eq (i : Fin 6) :
    referenceSeries i=C (RelativeTarget.baseMark i)+X (.inl i) := by
  unfold referenceSeries RelativeTarget.baseSeries RelativeSourceSubstitution.baseMap
  rw [map_add]
  change (substAlgHom (hasSubst_of_constantCoeff_zero
    RelativeSourceSubstitution.baseIn_zero)) (C (RelativeTarget.baseMark i))+
    (substAlgHom (hasSubst_of_constantCoeff_zero
      RelativeSourceSubstitution.baseIn_zero)) (X i)=_
  rw [substAlgHom_X]
  simp [RelativeSourceSubstitution.baseIn]

theorem reference_restrict (i : Fin 6) :
    restrict (referenceSeries i)=C (RelativeTarget.baseMark i)+X (.inl i) := by
  rw [referenceSeries_eq,map_add,restrict_C,restrict_X]
  rfl

theorem movingZ_restrict : restrict movingZ=restrict (referenceSeries 4) := by
  rw [movingZ,map_add,restrict_X]
  simp [keep]

theorem reference_root :
    (graphEquation (referenceSeries 0) (referenceSeries 1)
      (referenceSeries 4) commonC).eval (referenceSeries 5)=0 := by
  apply ctx.inj
  rw [map_zero,← Polynomial.eval_map_apply,map_graphEquation,graph_eval_field,
    ← reference_common_modulus]
  exact ActualGraph.graph_relation _ _ _ _
    (graphDen_nonzero referenceBase reference_marked)

noncomputable def q : Polynomial Eight :=
  graphEquation (restrict (referenceSeries 0)) (restrict (referenceSeries 1))
    (restrict (referenceSeries 4)) (restrict commonC)

theorem q_moving : q.eval (restrict movingY)=0 := by
  have h := congrArg restrict movingY_eq
  rw [map_zero,← Polynomial.eval_map_apply,map_graphEquation,movingZ_restrict] at h
  exact h

theorem q_reference : q.eval (restrict (referenceSeries 5))=0 := by
  have h := congrArg restrict reference_root
  rw [map_zero,← Polynomial.eval_map_apply,map_graphEquation] at h
  exact h

theorem q_mark : q.map constantCoeff=
    graphEquation (3:Rat) 5 (-6) (-2275/5696) := by
  rw [q,map_graphEquation]
  simp only [restrict_mark,referenceSeries_mark,commonC_mark]
  rfl

/-- The divided difference of this actual quadratic is expressed
using its derivative, without dividing by the difference of roots. -/
theorem quadratic_difference {R : Type*} [CommRing R] (A T z c x y : R) :
    (graphEquation A T z c).eval x-(graphEquation A T z c).eval y=
      (x-y)*((graphEquation A T z c).derivative.eval y+
        (graphEquation A T z c).coeff 2*(x-y)) := by
  simp [graphEquation,Polynomial.derivative_add,Polynomial.derivative_sub,
    Polynomial.derivative_mul,Polynomial.derivative_pow,
    Polynomial.coeff_sub,Polynomial.coeff_add,Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow,Polynomial.coeff_X,Polynomial.coeff_C] <;> ring

theorem movingY_restrict :
    restrict movingY=restrict (referenceSeries 5) := by
  let x := restrict movingY
  let y := restrict (referenceSeries 5)
  have hx : constantCoeff x= -5/2 := by
    dsimp only [x]
    rw [restrict_mark,movingY_mark]
  have hy : constantCoeff y= -5/2 := by
    dsimp only [y]
    rw [restrict_mark,referenceSeries_mark]
    rfl
  have hd : constantCoeff (q.derivative.eval y)=189288960/89 := by
    rw [← Polynomial.eval_map_apply,← Polynomial.derivative_map,q_mark,hy]
    exact Graph.RelativeFormalLift.anchor_derivative
  have hu : IsUnit (q.derivative.eval y+q.coeff 2*(x-y)) := by
    apply isUnit_iff_constantCoeff.mpr
    rw [map_add,map_mul,map_sub,hd,hx,hy,sub_self,mul_zero,add_zero]
    norm_num
  have h := quadratic_difference (restrict (referenceSeries 0))
    (restrict (referenceSeries 1)) (restrict (referenceSeries 4))
    (restrict commonC) x y
  change q.eval x-q.eval y=(x-y)*(q.derivative.eval y+q.coeff 2*(x-y)) at h
  rw [q_moving,q_reference,sub_self] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_right hu.ne_zero)

noncomputable def values : Index → Source
  | .inl i => if i=4 then movingZ else if i=5 then movingY else referenceSeries i
  | .inr j => if j=0 then rulingU else receivingA

def anchor : Index → Rat
  | .inl i => RelativeTarget.baseMark i
  | .inr j => if j=0 then Receiving.anchorInput.u else Receiving.anchorInput.a

theorem values_restrict (i : Index) :
    restrict (values i)=C (anchor i)+X i := by
  rcases i with i|j
  · fin_cases i <;> simp [values,anchor,movingZ_restrict,movingY_restrict,
      reference_restrict]
  · fin_cases j <;>
      simp [values,anchor,rulingU,receivingA,Receiving.anchorInput,
        restrict_C,restrict_X,keep]

noncomputable def evalSource : P →+* Source :=
  MvPolynomial.eval₂Hom C values

noncomputable def shift : P →+* P :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i => MvPolynomial.C (anchor i)+MvPolynomial.X i)

noncomputable def unshift : P →+* P :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i => MvPolynomial.X i-MvPolynomial.C (anchor i))

theorem unshift_shift : unshift.comp shift=RingHom.id P := by
  apply MvPolynomial.ringHom_ext
  · intro c; simp [unshift,shift]
  · intro i; simp [unshift,shift]

theorem shift_injective : Function.Injective shift :=
  Function.LeftInverse.injective (fun x => DFunLike.congr_fun unshift_shift x)

theorem eval_restrict :
    restrict.comp evalSource=MvPolynomial.coeToMvPowerSeries.ringHom.comp shift := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [evalSource,shift,restrict_C,MvPolynomial.coeToMvPowerSeries.ringHom_apply]
  · intro i
    simp [evalSource,shift,values_restrict,MvPolynomial.coeToMvPowerSeries.ringHom_apply]

/-- The actual eight absolute parameters are algebraically
independent over Q, despite the nine-dimensional relative source. -/
theorem evalSource_injective : Function.Injective evalSource := by
  intro x y h
  have hh := congrArg restrict h
  change (restrict.comp evalSource) x=(restrict.comp evalSource) y at hh
  rw [eval_restrict] at hh
  exact shift_injective (MvPolynomial.coe_injective hh)

noncomputable def genericToSource : F →+* K :=
  IsFractionRing.lift (ctx.inj.comp evalSource_injective)

theorem genericToSource_polynomial (p : P) :
    genericToSource (algebraMap P F p)=ctx.emb (evalSource p) :=
  IsFractionRing.lift_algebraMap (ctx.inj.comp evalSource_injective) p

theorem genericToSource_var (i : Index) :
    genericToSource (algebraMap P F (MvPolynomial.X i))=ctx.emb (values i) := by
  rw [genericToSource_polynomial]
  simp [evalSource]

noncomputable def genericBase : Receiving.GraphBase F :=
  ⟨algebraMap P F (MvPolynomial.X (.inl 0)),
   algebraMap P F (MvPolynomial.X (.inl 1)),
   algebraMap P F (MvPolynomial.X (.inl 2)),
   algebraMap P F (MvPolynomial.X (.inl 3)),
   algebraMap P F (MvPolynomial.X (.inl 4)),
   algebraMap P F (MvPolynomial.X (.inl 5))⟩

noncomputable def genericU : F := algebraMap P F (MvPolynomial.X (.inr 0))
noncomputable def genericA : F := algebraMap P F (MvPolynomial.X (.inr 1))

end Brent.Paper2.Geometry.AbsoluteParameterDominance
