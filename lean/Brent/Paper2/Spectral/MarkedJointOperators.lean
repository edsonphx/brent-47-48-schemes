import Brent.Paper2.Spectral.ActualGraphAnchor
import Brent.Paper2.Spectral.GraphComplement

/-! Actual marked ambient operators in the quadratic coefficient
algebra. All square, commutation and ambient trace checks are
expressed over Rat, before adjoining any of the square roots.
The check also includes the graph itself. -/
namespace Brent.Paper2.Spectral.MarkedJointOperators
open scoped BigOperators
open Residual.RationalAnchor
open GraphTransport
open ActualGraphAnchor (MK evaluate eval_add eval_sub eval_mul eval_zero eval_trace)

abbrev PB := Fin 2 → Fin 2 → PairM

def zeroP : PairM := liftM 0
def scalarP (r : Rat) : PairM := liftM (r • (1 : M))
def negP (p : PairM) : PairM := scale (-1) p

def pblock (a b c d : PairM) : PB :=
  fun i j => if i=0 then if j=0 then a else b else if j=0 then c else d

def pdiag (p : PairM) : PB := pblock p zeroP zeroP p

def prod (eta : Rat) (p q : PB) : PB :=
  fun i j => plus (times eta (p i 0) (q 0 j)) (times eta (p i 1) (q 1 j))

def difference (p q : PB) : PB := fun i j => minus (p i j) (q i j)

def traceBlock (p : PB) : Rat × Rat :=
  ((tracePair (p 0 0)).1 + (tracePair (p 1 1)).1,
   (tracePair (p 0 0)).2 + (tracePair (p 1 1)).2)

def S0 (g : Fin 9) : PB :=
  pblock (liftM (-(group g).b)) (scale (kappa g)⁻¹ (graphUm g))
    (negP (graphUp g)) (liftM (group g).b)

def J0 (g : Fin 9) : PB :=
  pblock zeroP (liftM grading) (liftM (-(kappa g • grading))) zeroP

def lambdaSq (g : Fin 9) : Rat := -chi g / kappa g
def muSq (g : Fin 9) : Rat := -kappa g

theorem lambdaSq_ne (g : Fin 9) : lambdaSq g≠0 := by
  exact div_ne_zero (neg_ne_zero.mpr (quad_units g).2.2) (quad_units g).2.1

theorem muSq_ne (g : Fin 9) : muSq g≠0 :=
  neg_ne_zero.mpr (quad_units g).2.1

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem squareS_checks : ∀ g : Fin 9, ∀ i j : Fin 2,
    zeroPair (difference (prod (eta g) (S0 g) (S0 g))
      (pdiag (scalarP (lambdaSq g))) i j) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem squareJ_checks : ∀ g : Fin 9, ∀ i j : Fin 2,
    zeroPair (difference (prod (eta g) (J0 g) (J0 g))
      (pdiag (scalarP (muSq g))) i j) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem commute_checks : ∀ g : Fin 9, ∀ i j : Fin 2,
    zeroPair (difference (prod (eta g) (S0 g) (J0 g))
      (prod (eta g) (J0 g) (S0 g)) i j) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace_checks : ∀ g : Fin 9,
    traceBlock (S0 g)=(0,0) ∧ traceBlock (J0 g)=(0,0) ∧
      traceBlock (prod (eta g) (S0 g) (J0 g))=(0,0) := by decide +kernel

section Splitting
variable {K : Type*} [Field K] [Algebra Rat K]
abbrev MB (K : Type*) := Matrix (Fin 2) (Fin 2) (MK K)

def evalBlock (e : K) (p : PB) : MB K := fun i j => evaluate e (p i j)

theorem evalBlock_prod (e : K) (eta : Rat)
    (he : e*e= -algebraMap Rat K eta) (p q : PB) :
    evalBlock e (prod eta p q)=evalBlock e p*evalBlock e q := by
  ext i j : 1
  simp only [evalBlock,prod,Matrix.mul_apply,Fin.sum_univ_two,
    eval_add,eval_mul e eta he]

theorem evalBlock_difference (e : K) (p q : PB)
    (h : ∀ i j, zeroPair (difference p q i j)) :
    evalBlock e p=evalBlock e q := by
  ext i j : 1
  have hh := eval_zero e _ (h i j)
  rw [difference,eval_sub] at hh
  exact sub_eq_zero.mp hh

theorem evalBlock_diag (e : K) (r : Rat) :
    evalBlock e (pdiag (scalarP r))=
      diag (algebraMap Rat K r • (1 : MK K))
        (algebraMap Rat K r • (1 : MK K)) := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [evalBlock,pdiag,pblock,scalarP,zeroP,diag,block,
      ActualGraphAnchor.eval_lift,ActualGraphAnchor.lift_smul,
      ActualGraphAnchor.lift_one,ActualGraphAnchor.lift_zero]

def S (g : Fin 9) (e : K) : MB K := evalBlock e (S0 g)
def J (g : Fin 9) (e : K) : MB K := evalBlock e (J0 g)

theorem squareS (g : Fin 9) (e : K)
    (he : e*e= -algebraMap Rat K (eta g)) :
    S g e*S g e=diag (algebraMap Rat K (lambdaSq g) • (1 : MK K))
      (algebraMap Rat K (lambdaSq g) • (1 : MK K)) := by
  have h := evalBlock_difference e _ _ (squareS_checks g)
  rw [evalBlock_prod e (eta g) he,evalBlock_diag] at h
  exact h

theorem squareJ (g : Fin 9) (e : K)
    (he : e*e= -algebraMap Rat K (eta g)) :
    J g e*J g e=diag (algebraMap Rat K (muSq g) • (1 : MK K))
      (algebraMap Rat K (muSq g) • (1 : MK K)) := by
  have h := evalBlock_difference e _ _ (squareJ_checks g)
  rw [evalBlock_prod e (eta g) he,evalBlock_diag] at h
  exact h

theorem commute (g : Fin 9) (e : K)
    (he : e*e= -algebraMap Rat K (eta g)) : Commute (S g e) (J g e) := by
  have h := evalBlock_difference e _ _ (commute_checks g)
  rw [evalBlock_prod e (eta g) he,evalBlock_prod e (eta g) he] at h
  exact h

def blockTrace (p : MB K) : K := (p 0 0).trace+(p 1 1).trace

theorem trace_eval (e : K) (p : PB) (h : traceBlock p=(0,0)) :
    blockTrace (evalBlock e p)=0 := by
  have hh : tracePair (plus (p 0 0) (p 1 1))=(0,0) := by
    simpa [traceBlock,tracePair,plus,Matrix.trace_add] using h
  have hzero := eval_trace e _ hh
  rw [eval_add,Matrix.trace_add] at hzero
  exact hzero

theorem ambient_traces (g : Fin 9) (e : K)
    (he : e*e= -algebraMap Rat K (eta g)) :
    blockTrace (S g e)=0 ∧ blockTrace (J g e)=0 ∧
      blockTrace (S g e*J g e)=0 := by
  obtain ⟨hs,hj,hp⟩ := trace_checks g
  refine ⟨trace_eval e _ hs,trace_eval e _ hj,?_⟩
  have h := trace_eval e _ hp
  rw [evalBlock_prod e (eta g) he] at h
  exact h

theorem S_shape (g : Fin 9) (e : K) :
    S g e=block (-ActualGraphAnchor.b g)
      ((ActualGraphAnchor.k g)⁻¹ • ActualGraphAnchor.Um g e)
      (-ActualGraphAnchor.Up g e) (ActualGraphAnchor.b g) := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [S,evalBlock,S0,pblock,block,negP,ActualGraphAnchor.eval_lift,
      ActualGraphAnchor.eval_scale,ActualGraphAnchor.lift_neg,
      ActualGraphAnchor.b,ActualGraphAnchor.k,ActualGraphAnchor.Um,
      ActualGraphAnchor.Up]

theorem J_shape (g : Fin 9) (e : K) :
    J g e=block 0 ActualGraphAnchor.gamma
      (-(ActualGraphAnchor.k g • ActualGraphAnchor.gamma)) 0 := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [J,evalBlock,J0,pblock,block,zeroP,ActualGraphAnchor.eval_lift,
      ActualGraphAnchor.lift_neg,ActualGraphAnchor.lift_zero,
      ActualGraphAnchor.lift_smul,ActualGraphAnchor.gamma,ActualGraphAnchor.k]

theorem marked_invariant (g : Fin 9) (e : K)
    (he : e*e= -algebraMap Rat K (eta g)) :
    invariant (S g e) (ActualGraphAnchor.T g e) ∧
      invariant (J g e) (ActualGraphAnchor.T g e) := by
  obtain ⟨hj,hs⟩ := ActualGraphAnchor.graph_equations g e he
  have hk := ActualGraphAnchor.k_ne_zero (K:=K) g
  rw [S_shape,J_shape]
  constructor
  · unfold invariant bottom top
    simp only [block,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.head_cons,Matrix.head_fin_const,Matrix.mul_smul,
      Matrix.smul_mul]
    ext i j
    have hh := congrArg (fun m : MK K => m i j) hs
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
      smul_eq_mul,Matrix.zero_apply] at hh
    simp only [Matrix.add_apply,Matrix.neg_apply,Matrix.mul_add,
      Matrix.mul_neg,Matrix.neg_mul,Matrix.smul_apply,smul_eq_mul]
    field_simp [hk]
    linear_combination -hh
  · simpa [invariant,bottom,top,block] using hj.symm

end Splitting
end Brent.Paper2.Spectral.MarkedJointOperators
