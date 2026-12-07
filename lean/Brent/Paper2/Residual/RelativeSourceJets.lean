import Brent.Paper2.Residual.RelativeTargetBinding
import Brent.Formal.SeriesJet
import Brent.Paper2.Residual.ActualAnchorVertical

/-! Bind the first-order directions of the actual formal source.
The vertical derivatives of the reference base vanish exactly.
The two implicit roots are differentiated by polynomial
evaluation in the dual-number ring, not by a finite difference.
The remaining numerical task is evaluation of the physical
matrix formulas on these specified jets. -/
namespace Brent.Paper2.Residual.RelativeSourceJets
open scoped BigOperators
open MvPowerSeries Brent.Formal
open RelativeAugmentedChart (Free)
open RelativeSourceSubstitution (Source K ctx baseMap baseIn)
open RelativeGraphSource
open RelativeReceivingRoot (receivingB receivingB_mark receivingB_root p p_mark)
open Nonlinear RegularAt
noncomputable section

abbrev D := DualNumber Rat

def jet (j : Fin 3) : Source →+* D := jetAt (Sum.inr j : Free)
def first (j : Fin 3) (x : Source) : Rat := (jet j x).snd

theorem jet_fst (j : Fin 3) (x : Source) : (jet j x).fst=constantCoeff x := rfl
theorem jet_C (j : Fin 3) (q : Rat) : jet j (C q)=TrivSqZeroExt.inl q :=
  jetAt_C _ _
theorem jet_X (j : Fin 3) (i : Free) :
    jet j (X i)=if i=Sum.inr j then DualNumber.eps else 0 :=
  jetAt_X _ _

theorem baseMap_first (j : Fin 3) (x : RelativeTarget.BaseRing) :
    first j (baseMap x)=0 := by
  change coeff (Finsupp.single (Sum.inr j : Free) 1) (subst baseIn x)=0
  rw [Brent.Formal.coeff_single_subst RelativeSourceSubstitution.baseIn_zero]
  simp [baseIn,coeff_X,Finsupp.single_left_inj one_ne_zero]

theorem baseMap_jet (j : Fin 3) (x : RelativeTarget.BaseRing) :
    jet j (baseMap x)=TrivSqZeroExt.inl (constantCoeff x) := by
  apply TrivSqZeroExt.ext
  · exact baseMap_mark x
  · exact baseMap_first j x

theorem reference_jet (j : Fin 3) (i : Fin 6) :
    jet j (referenceSeries i)=TrivSqZeroExt.inl (RelativeTarget.baseMark i) := by
  rw [referenceSeries,baseMap_jet]
  simp [RelativeTarget.baseSeries]

theorem commonC_jet (j : Fin 3) :
    jet j commonC=TrivSqZeroExt.inl (-2275/5696 : Rat) := by
  have hz : first j commonC=0 := baseMap_first j _
  apply TrivSqZeroExt.ext
  · exact commonC_mark
  · exact hz

theorem movingZ_jet (j : Fin 3) :
    jet j movingZ=⟨-6,if j=0 then 1 else 0⟩ := by
  rw [movingZ,map_add,reference_jet,jet_X]
  fin_cases j <;> rfl

theorem rulingU_jet (j : Fin 3) :
    jet j rulingU=⟨Receiving.anchorInput.u,if j=1 then 1 else 0⟩ := by
  rw [rulingU,map_add,jet_C,jet_X]
  fin_cases j <;> rfl

theorem receivingA_jet (j : Fin 3) :
    jet j receivingA=⟨Receiving.anchorInput.a,if j=2 then 1 else 0⟩ := by
  rw [receivingA,map_add,jet_C,jet_X]
  fin_cases j <;> rfl

/-- Exact polynomial identity for the infinitesimal change of
the evaluation point. Coefficient jets can be arbitrary. -/
theorem eval_snd_change (P : Polynomial D) (a t : Rat) :
    (P.eval (⟨a,t⟩ : D)).snd=
      (P.eval (TrivSqZeroExt.inl a)).snd+
        (P.derivative.eval (TrivSqZeroExt.inl a)).fst*t := by
  induction P using Polynomial.induction_on with
  | C c => simp [Polynomial.derivative_C]
  | add P Q hP hQ =>
    simp only [Polynomial.eval_add,Polynomial.derivative_add,
      TrivSqZeroExt.snd_add,TrivSqZeroExt.fst_add,hP,hQ]
    ring
  | mul_X P ih =>
    have hf : (P.eval (⟨a,t⟩ : D)).fst=
        (P.eval (TrivSqZeroExt.inl a)).fst := by
      change TrivSqZeroExt.fstHom _ _ (P.eval (⟨a,t⟩ : D))=_
      rw [← Polynomial.eval_map_apply,← Polynomial.eval_map_apply]
      rfl
    simp only [Polynomial.eval_mul,Polynomial.eval_X,Polynomial.derivative_mul,
      Polynomial.derivative_X,mul_one,Polynomial.eval_add,TrivSqZeroExt.fst_add,
      DualNumber.snd_mul,TrivSqZeroExt.fst_mul,ih,hf]
    change _=_
    ring

/-- The preceding identity determines the derivative of a formal
simple root regardless of which Hensel lift was chosen. -/
theorem implicit_first (j : Fin 3) (P : Polynomial Source) (x : Source)
    (hx : P.eval x=0)
    (hd : (P.map constantCoeff).derivative.eval (constantCoeff x)≠0) :
    first j x=
      -((P.map (jet j)).eval (TrivSqZeroExt.inl (constantCoeff x))).snd/
        (P.map constantCoeff).derivative.eval (constantCoeff x) := by
  have he := congrArg (jet j) hx
  rw [map_zero,← Polynomial.eval_map_apply] at he
  have hs := congrArg (fun z : D => z.snd) he
  have hj : jet j x=⟨constantCoeff x,first j x⟩ := rfl
  rw [hj,eval_snd_change] at hs
  have hh :
      ((P.map (jet j)).derivative.eval
        (TrivSqZeroExt.inl (constantCoeff x))).fst=
        (P.map constantCoeff).derivative.eval (constantCoeff x) := by
    let f : D →+* Rat := TrivSqZeroExt.fstHom Rat Rat
    change f _=_
    rw [← Polynomial.eval_map_apply,← Polynomial.derivative_map,
      Polynomial.map_map]
    rfl
  rw [hh] at hs
  apply (eq_div_iff hd).mpr
  linarith

/-- Direct evaluation of the actual quadratic graph relation
gives the precise rational tangent, with the modulus held fixed. -/
theorem graph_jet_equation (j : Fin 3) :
    (Graph.RelativeFormalLift.graphEquation
      (TrivSqZeroExt.inl (3 : Rat) : D)
      (TrivSqZeroExt.inl (5 : Rat))
      (⟨-6,if j=0 then 1 else 0⟩ : D)
      (TrivSqZeroExt.inl (-2275/5696 : Rat))).eval
      (jet j movingY)=0 := by
  have he := congrArg (jet j) movingY_eq
  rw [map_zero,← Polynomial.eval_map_apply,
    Graph.RelativeFormalLift.map_graphEquation,reference_jet,reference_jet,
    movingZ_jet,commonC_jet] at he
  exact he

theorem movingY_first (j : Fin 3) :
    first j movingY=(3995/10563 : Rat)*(if j=0 then 1 else 0) := by
  have he := congrArg (fun x : D => x.snd) (graph_jet_equation j)
  rw [show jet j movingY=⟨-5/2,first j movingY⟩ from
    TrivSqZeroExt.ext _ _ movingY_mark rfl] at he
  fin_cases j <;>
    norm_num [Graph.RelativeFormalLift.graphEquation,Polynomial.eval_add,
      Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_C,Polynomial.eval_X,pow_succ,DualNumber.snd_mul,
      TrivSqZeroExt.fst_mul,TrivSqZeroExt.fst_add,TrivSqZeroExt.snd_add,
      TrivSqZeroExt.fst_sub,TrivSqZeroExt.snd_sub] at he ⊢ <;>
    linarith

theorem movingY_jet (j : Fin 3) :
    jet j movingY=⟨-5/2,(3995/10563 : Rat)*(if j=0 then 1 else 0)⟩ := by
  apply TrivSqZeroExt.ext
  · exact movingY_mark
  · exact movingY_first j

theorem receivingB_derivative :
    (p.map constantCoeff).derivative.eval (constantCoeff receivingB)≠0 := by
  rw [p_mark,receivingB_mark]
  exact RelativeReceivingRoot.anchor_derivative_nonzero

/-- The implicit receiving coordinate is now expressed by an exact
derivative of its physical determinant pencil. No arbitrary
velocity of the root is allowed. -/
theorem receivingB_first (j : Fin 3) :
    first j receivingB=
      -((p.map (jet j)).eval (TrivSqZeroExt.inl Receiving.anchorInput.b)).snd/
        (RelativeReceivingRoot.cubicPolynomial RelativeReceivingRoot.offsetMark
          RelativeReceivingRoot.slopeMark).derivative.eval Receiving.anchorInput.b := by
  have h := implicit_first j p receivingB receivingB_root receivingB_derivative
  rw [receivingB_mark,p_mark] at h
  exact h

theorem receivingB_jet (j : Fin 3) :
    jet j receivingB=⟨Receiving.anchorInput.b,
      -((p.map (jet j)).eval (TrivSqZeroExt.inl Receiving.anchorInput.b)).snd/
        (RelativeReceivingRoot.cubicPolynomial RelativeReceivingRoot.offsetMark
          RelativeReceivingRoot.slopeMark).derivative.eval Receiving.anchorInput.b⟩ := by
  apply TrivSqZeroExt.ext
  · exact receivingB_mark
  · exact receivingB_first j

/-! The original source observable is exactly the lift of the
corresponding physical slice. The spectral coordinate choice
cannot change the vertical derivative. -/
variable (hc : ∀ g i j,
  Commute (Receiving.aggregate RelativeReceivingRoot.actualSource
    RelativeReceivingRoot.actualInput g i*Receiving.inv (RelativeCommuteTransport.oldReference g))
    (Receiving.aggregate RelativeReceivingRoot.actualSource
      RelativeReceivingRoot.actualInput g j*Receiving.inv (RelativeCommuteTransport.oldReference g)))

def observation (i : Fin 3) : Source :=
  let n := ActualAnchor.verticalRows i
  RegularAt.lift ctx (RelativeFrameAt.slices_regular 0 (Fin.ofNat 8 (n.val/64))
    (Fin.ofNat 8 (n.val/8)) (Fin.ofNat 8 n.val))

theorem observation_pullback (i : Fin 3) :
    RelativeSourceSubstitution.hom (RelativeActualPair.actualPair hc)
      (let n := ActualAnchor.verticalRows i
       RelativePairChart.pair C RelativeAugmentedChart.x 0
         (Fin.ofNat 8 (n.val/64)) (Fin.ofNat 8 (n.val/8)) (Fin.ofNat 8 n.val))=
      observation i := by
  apply ctx.inj
  dsimp only [observation]
  rw [RegularAt.lift_emb]
  exact congrFun (congrFun (RelativeSourceSubstitution.pair_physical
    (RelativeActualPair.actualPair hc) 0
    (Fin.ofNat 8 ((ActualAnchor.verticalRows i).val/64))))
    (Fin.ofNat 8 ((ActualAnchor.verticalRows i).val/8)))
    (Fin.ofNat 8 (ActualAnchor.verticalRows i).val)

def physicalJac : Matrix (Fin 3) (Fin 3) Rat := fun i j => first j (observation i)

/-- Once the exact physical jet evaluation is bound to this matrix,
the existing denominator-safe modular determinant theorem applies. -/
theorem physicalJac_nonzero
    (hb : ∀ i j, RationalReduction.good (p:=3943) (physicalJac i j) ∧
      RationalReduction.red (p:=3943) (physicalJac i j)=ActualAnchor.verticalMinorF i j) :
    physicalJac.det≠0 := by
  letI : Fact (Nat.Prime 3943) := ⟨by norm_num⟩
  apply RationalReduction.det_nonzero_of_binding _ _ hb
  rw [ActualAnchor.vertical_minor_mod]
  decide

end
end Brent.Paper2.Residual.RelativeSourceJets
