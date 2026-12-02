import Brent.Paper2.Nonlinear.Agent33MarkedDescentRoots

/-! Retain the six independent reference variables AND the ruling
variable, while killing the graph displacement and the receiving-a
displacement. The marked graph root specializes to the reference y
by exact quadratic uniqueness, not by agreement of constants alone. -/
namespace Brent.Paper2.Nonlinear.Agent33MarkedDescentIndependence
open Residual MvPowerSeries
open RelativeSourceSubstitution (Source K ctx baseMap baseIn)
open RelativeGraphSource (referenceSeries referenceBase commonC movingZ movingY
  movingY_eq movingY_mark rulingU reference_common_modulus graph_eval_field
  graphDen_nonzero reference_marked)
open Graph.RelativeFormalLift (graphEquation map_graphEquation)
noncomputable section

abbrev Target := MvPowerSeries (Fin 7) Rat

def variables : RelativeAugmentedChart.Free → Target
  | Sum.inl i => X (Fin.castSucc i)
  | Sum.inr i => if i=1 then X 6 else 0

theorem variables_centered (i : RelativeAugmentedChart.Free) :
    constantCoeff (variables i)=0 := by
  cases i with
  | inl i => simp [variables]
  | inr i => by_cases h : i=1 <;> simp [variables,h]

def retract : Source →+* Target :=
  (substAlgHom (hasSubst_of_constantCoeff_zero variables_centered)).toRingHom

theorem retract_X (i : RelativeAugmentedChart.Free) :
    retract (X i)=variables i :=
  substAlgHom_X (hasSubst_of_constantCoeff_zero variables_centered) i

theorem retract_C (a : Rat) : retract (C a)=C a :=
  (substAlgHom (hasSubst_of_constantCoeff_zero variables_centered)).commutes a

theorem retract_mark (p : Source) :
    constantCoeff (retract p)=constantCoeff p := by
  let q := constantCoeff p
  have hz : constantCoeff (p-C q)=0 := by simp [q]
  have h := constantCoeff_subst_eq_zero
    (hasSubst_of_constantCoeff_zero variables_centered) variables_centered hz
  change constantCoeff (retract (p-C q))=0 at h
  rw [map_sub,map_sub,retract_C,constantCoeff_C] at h
  exact sub_eq_zero.mp h

theorem referenceSeries_eq (i : Fin 6) :
    referenceSeries i=C (RelativeTarget.baseMark i)+X (Sum.inl i) := by
  unfold referenceSeries RelativeTarget.baseSeries
  rw [map_add]
  congr 1
  · exact (substAlgHom
      (hasSubst_of_constantCoeff_zero RelativeSourceSubstitution.baseIn_zero)).commutes _
  · exact substAlgHom_X
      (hasSubst_of_constantCoeff_zero RelativeSourceSubstitution.baseIn_zero) i

theorem retract_reference (i : Fin 6) :
    retract (referenceSeries i)=C (RelativeTarget.baseMark i)+X (Fin.castSucc i) := by
  rw [referenceSeries_eq,map_add,retract_C,retract_X]
  rfl

theorem retract_movingZ : retract movingZ=retract (referenceSeries 4) := by
  rw [movingZ,map_add,retract_X]
  simp [variables]

theorem retract_rulingU : retract rulingU=C 1+X 6 := by
  rw [rulingU,map_add,retract_C,retract_X]
  rfl

theorem reference_root :
    (graphEquation (referenceSeries 0) (referenceSeries 1)
      (referenceSeries 4) commonC).eval (referenceSeries 5)=0 := by
  apply ctx.inj
  rw [map_zero,← Polynomial.eval_map_apply,map_graphEquation,graph_eval_field]
  change ctx.emb commonC*ActualGraph.g1 referenceBase.A referenceBase.T
    referenceBase.z referenceBase.y+ActualGraph.g0 referenceBase.A referenceBase.T
    referenceBase.z referenceBase.y=0
  rw [← reference_common_modulus]
  unfold Receiving.GraphBase.c ActualGraph.cgraph
  rw [div_mul_cancel₀ _ (graphDen_nonzero referenceBase reference_marked)]
  ring

/-- Uniqueness of the quadratic graph root in the specified residue
class. This is a domain argument with a unit divided difference. -/
theorem graph_unique (A T z c x y : Target)
    (hA : constantCoeff A=3) (hT : constantCoeff T=5)
    (hz : constantCoeff z= -6) (hc : constantCoeff c= -2275/5696)
    (hx : constantCoeff x= -5/2) (hy : constantCoeff y= -5/2)
    (h1 : (graphEquation A T z c).eval x=0)
    (h2 : (graphEquation A T z c).eval y=0) : x=y := by
  let B := (1-c)*4*T*((A+1)*(A+T^2))*(A+T)^2*z*(z+2)
  let D := 16*A*T*T*((A+1)*(A+T^2))*(z+2)
  have hmark : constantCoeff (B-D*(x+y)) = (189288960/89 : Rat) := by
    norm_num [B,D,map_sub,map_add,map_mul,map_pow,hA,hT,hz,hc,hx,hy]
  have hn : B-D*(x+y)≠0 := by
    intro h
    rw [h,map_zero] at hmark
    norm_num at hmark
  have h : (x-y)*(B-D*(x+y))=0 := by
    simp [graphEquation] at h1 h2
    dsimp [B,D]
    linear_combination h1-h2
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hn)

theorem retract_movingY : retract movingY=retract (referenceSeries 5) := by
  have h1 := congrArg retract movingY_eq
  rw [map_zero,← Polynomial.eval_map_apply,map_graphEquation,retract_movingZ] at h1
  have h2 := congrArg retract reference_root
  rw [map_zero,← Polynomial.eval_map_apply,map_graphEquation] at h2
  apply graph_unique (retract (referenceSeries 0)) (retract (referenceSeries 1))
    (retract (referenceSeries 4)) (retract commonC)
  · rw [retract_mark,RelativeGraphSource.referenceSeries_mark]; rfl
  · rw [retract_mark,RelativeGraphSource.referenceSeries_mark]; rfl
  · rw [retract_mark,RelativeGraphSource.referenceSeries_mark]; rfl
  · rw [retract_mark,RelativeGraphSource.commonC_mark]
  · rw [retract_mark,movingY_mark]
  · rw [retract_mark,RelativeGraphSource.referenceSeries_mark]; rfl
  · exact h1
  · exact h2

def coordinates : Fin 7 → Source :=
  ![referenceSeries 0,referenceSeries 1,referenceSeries 2,referenceSeries 3,
    movingZ,movingY,rulingU]

def center : Fin 7 → Rat := ![3,5,6,3,-6,-5/2,1]

theorem retract_coordinates (i : Fin 7) :
    retract (coordinates i)=C (center i)+X i := by
  fin_cases i <;>
    simp [coordinates,center,retract_movingZ,retract_movingY,retract_reference,
      retract_rulingU,RelativeTarget.baseMark]

abbrev P := MvPolynomial (Fin 7) Rat

def shifted : P →+* P :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i => MvPolynomial.C (center i)+MvPolynomial.X i)

def unshifted : P →+* P :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i => MvPolynomial.X i-MvPolynomial.C (center i))

theorem undo_shift : unshifted.comp shifted=RingHom.id P := by
  ext <;> simp [shifted,unshifted] <;> ring

theorem shifted_injective : Function.Injective shifted := by
  apply Function.LeftInverse.injective (g:=unshifted)
  intro x
  exact DFunLike.congr_fun undo_shift x

def formalEval : P →+* Source :=
  MvPolynomial.eval₂Hom MvPowerSeries.C coordinates

def polyToSeries : P →+* Target := MvPolynomial.coeToMvPowerSeries.ringHom

theorem retract_eval : retract.comp formalEval=polyToSeries.comp shifted := by
  ext <;> simp [formalEval,shifted,polyToSeries,retract_C,retract_coordinates]

theorem formalEval_injective : Function.Injective formalEval := by
  intro p q h
  have he := congrArg retract h
  change (retract.comp formalEval) p=(retract.comp formalEval) q at he
  rw [retract_eval] at he
  exact shifted_injective (MvPolynomial.coe_injective (Fin 7) Rat he)

def fieldEval : P →+* K := ctx.emb.comp formalEval

theorem fieldEval_injective : Function.Injective fieldEval :=
  ctx.inj.comp formalEval_injective

/-- This is the seven-variable independence with u as last coordinate.
It is deliberately not yet an independence assertion with ell last. -/
theorem fieldEval_coordinates (i : Fin 7) :
    fieldEval (MvPolynomial.X i)=ctx.emb (coordinates i) := by
  simp [fieldEval,formalEval]

def parameterFieldMap : FractionRing P →+* K :=
  IsFractionRing.lift fieldEval_injective

theorem parameterFieldMap_on_polynomials (p : P) :
    parameterFieldMap (algebraMap P (FractionRing P) p)=fieldEval p :=
  IsFractionRing.lift_algebraMap fieldEval_injective p

end
end Brent.Paper2.Nonlinear.Agent33MarkedDescentIndependence
