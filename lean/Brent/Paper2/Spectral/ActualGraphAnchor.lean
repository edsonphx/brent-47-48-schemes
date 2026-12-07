import Brent.Paper2.Spectral.TransferFromGraph
import Brent.Paper2.Residual.RationalGraphAnchor
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Interpret the exact two-coefficient rational anchor identities
in any characteristic-zero splitting field. In particular the
graph equations and all three restriction traces are consequences
of the actual archived coefficients, not separate assumptions. -/
namespace Brent.Paper2.Spectral.ActualGraphAnchor
open Residual.RationalAnchor
open scoped BigOperators
variable {K : Type*} [Field K] [Algebra Rat K]

abbrev MK (K : Type*) := Matrix I I K

def lift (A : M) : MK K := A.map (algebraMap Rat K)

theorem lift_add (A B : M) : lift (A+B)=lift (K:=K) A+lift B := by
  ext i j
  simp [lift,Matrix.add_apply]

theorem lift_sub (A B : M) : lift (A-B)=lift (K:=K) A-lift B := by
  ext i j
  simp [lift,Matrix.sub_apply]

theorem lift_neg (A : M) : lift (-A)= -lift (K:=K) A := by
  ext i j
  simp [lift]

theorem lift_zero : lift (K:=K) 0=0 := by
  ext i j
  simp [lift]

theorem lift_one : lift (K:=K) 1=1 := by
  ext i j
  by_cases h : i=j <;> simp [lift,Matrix.one_apply,h]

theorem lift_mul (A B : M) : lift (A*B)=lift (K:=K) A*lift B := by
  ext i j
  simp [lift,Matrix.mul_apply,map_sum,map_mul]

theorem lift_smul (r : Rat) (A : M) :
    lift (r • A)=algebraMap Rat K r • lift A := by
  ext i j
  simp [lift,Matrix.smul_apply,smul_eq_mul]

theorem lift_trace (A : M) :
    (lift (K:=K) A).trace=algebraMap Rat K A.trace := by
  simp [Matrix.trace,lift,map_sum]

def evaluate (e : K) (p : PairM) : MK K :=
  lift p.1+e • lift p.2

theorem eval_add (e : K) (p q : PairM) :
    evaluate e (plus p q)=evaluate e p+evaluate e q := by
  simp only [evaluate,plus,lift_add,smul_add]
  abel

theorem eval_sub (e : K) (p q : PairM) :
    evaluate e (minus p q)=evaluate e p-evaluate e q := by
  simp only [evaluate,minus,lift_sub,smul_sub]
  abel

theorem eval_scale (e : K) (r : Rat) (p : PairM) :
    evaluate e (scale r p)=algebraMap Rat K r • evaluate e p := by
  simp only [evaluate,scale,lift_smul,smul_add,smul_smul]
  rw [mul_comm e (algebraMap Rat K r)]

theorem eval_lift (e : K) (A : M) :
    evaluate e (liftM A)=lift A := by
  simp [evaluate,liftM,lift_zero]

theorem eval_mul (e : K) (eta : Rat)
    (he : e*e= -algebraMap Rat K eta) (p q : PairM) :
    evaluate e (times eta p q)=evaluate e p*evaluate e q := by
  simp only [times,evaluate,Nonlinear.Receiving.cache_eq,lift_add,
    lift_sub,lift_mul,lift_smul,Matrix.add_mul,Matrix.mul_add,
    Matrix.mul_smul,Matrix.smul_mul,smul_smul,smul_add,he,neg_smul]
  abel

theorem eval_zero (e : K) (p : PairM) (h : zeroPair p) :
    evaluate e p=0 := by
  have h1 : p.1=0 := Matrix.ext fun i j => (h i j).1
  have h2 : p.2=0 := Matrix.ext fun i j => (h i j).2
  simp [evaluate,h1,h2,lift_zero]

theorem eval_trace (e : K) (p : PairM) (h : tracePair p=(0,0)) :
    (evaluate e p).trace=0 := by
  have h1 : p.1.trace=0 := congrArg Prod.fst h
  have h2 : p.2.trace=0 := congrArg Prod.snd h
  simp [evaluate,Matrix.trace_add,Matrix.trace_smul,lift_trace,h1,h2]

def T (g : Fin 9) (e : K) : MK K := evaluate e (graphT g)
def Um (g : Fin 9) (e : K) : MK K := evaluate e (graphUm g)
def Up (g : Fin 9) (e : K) : MK K := evaluate e (graphUp g)
def gamma : MK K := lift grading
def b (g : Fin 9) : MK K := lift (group g).b
def k (g : Fin 9) : K := algebraMap Rat K (kappa g)

theorem k_ne_zero (g : Fin 9) : k (K:=K) g≠0 := by
  intro hz
  apply (quad_units g).2.1
  exact (algebraMap Rat K).injective (by simpa [k] using hz)

theorem gamma_square : gamma (K:=K)*gamma=1 := by
  rw [gamma,← lift_mul,show grading*grading=1 by decide,lift_one]

theorem graph_equations (g : Fin 9) (e : K)
    (he : e*e= -algebraMap Rat K (eta g)) :
    T g e*gamma*T g e= -(k g • gamma) ∧
    T g e*Um g e*T g e-k g • (T g e*b g+b g*T g e)+
      k g • Up g e=0 := by
  obtain ⟨h1,h2⟩ := invariant_graph_checks g
  have h₁ := eval_zero e _ h1
  have h₂ := eval_zero e _ h2
  simp only [graphFirst,eval_add,eval_mul e (eta g) he,eval_lift,
    lift_smul] at h₁
  simp only [graphSecond,eval_add,eval_sub,eval_mul e (eta g) he,
    eval_lift,eval_scale] at h₂
  constructor
  · exact eq_neg_of_add_eq_zero_left h₁
  · exact h₂

def graphSRestriction (g : Fin 9) (e : K) : MK K :=
  -b g+(k g)⁻¹ • (Um g e*T g e)
def graphJRestriction (g : Fin 9) (e : K) : MK K := gamma*T g e

theorem restriction_S (g : Fin 9) (e : K)
    (he : e*e= -algebraMap Rat K (eta g)) :
    evaluate e (restrictS g)=graphSRestriction g e := by
  simp [restrictS,graphSRestriction,eval_add,eval_lift,eval_scale,
    eval_mul e (eta g) he,lift_neg,k,Um,T,b]

theorem restriction_J (g : Fin 9) (e : K)
    (he : e*e= -algebraMap Rat K (eta g)) :
    evaluate e (restrictJ g)=graphJRestriction g e := by
  simp [restrictJ,graphJRestriction,eval_mul e (eta g) he,eval_lift,T,gamma]

theorem restriction_traces (g : Fin 9) (e : K)
    (he : e*e= -algebraMap Rat K (eta g)) :
    (graphSRestriction g e).trace=0 ∧
    (graphJRestriction g e).trace=0 ∧
    (graphSRestriction g e*graphJRestriction g e).trace=0 := by
  obtain ⟨hs,hj,hp⟩ := graph_trace_checks g
  have h1 := eval_trace e _ hs
  have h2 := eval_trace e _ hj
  have h3 := eval_trace e _ hp
  rw [restriction_S g e he] at h1
  rw [restriction_J g e he] at h2
  rw [eval_mul e (eta g) he,restriction_S g e he,restriction_J g e he] at h3
  exact ⟨h1,h2,h3⟩

/-- The grading used by all nine actual groups is the same one
used to select the packed transfer coordinates. -/
theorem transfer_parity (g : Fin 9) :
    grading*(group g).X*grading= -(group g).X ∧
    grading*(group g).Z*grading=(group g).Z := by
  have h : ∀ g : Fin 9, ∀ i j : I,
      (grading*(group g).X*grading) i j=(-(group g).X) i j ∧
      (grading*(group g).Z*grading) i j=(group g).Z i j := by decide
  exact ⟨Matrix.ext fun i j => (h g i j).1,
    Matrix.ext fun i j => (h g i j).2⟩

theorem graph_T_formula (g : Fin 9) (e : K) :
    T g e=lift (group g).X+e •
      (lift (group g).Z+algebraMap Rat K (delta g) • (1 : MK K)) := by
  simp only [T,evaluate,graphT,lift_add,lift_smul,lift_one]

end Brent.Paper2.Spectral.ActualGraphAnchor
