import Brent.Paper2.Ambient.QSeriesIntegral

/-! Coefficientwise Picard iteration for a causal formal vector field.
Causality means that coefficient n of the right side depends only on
coefficients through n of the state. It is checked separately for the
rational functions defining the actual sixth-line transport. -/
namespace Brent.Paper2.Ambient.QSeriesODE
open PowerSeries QSeriesIntegral

variable {K I : Type*} [CommRing K] [Algebra Rat K]

abbrev State (K I : Type*) [CommRing K] := I → PowerSeries K

def Agree (n : Nat) (x y : State K I) : Prop :=
  ∀ i m, m<n → coeff m (x i)=coeff m (y i)

def Causal (F : State K I → State K I) : Prop :=
  ∀ n x y, Agree n x y → Agree n (F x) (F y)

theorem agree_mono {n m : Nat} {x y : State K I}
    (h : Agree n x y) (hm : m≤n) : Agree m x y :=
  fun i j hj => h i j (lt_of_lt_of_le hj hm)

theorem agree_trans {n : Nat} {x y z : State K I}
    (h : Agree n x y) (g : Agree n y z) : Agree n x z :=
  fun i j hj => (h i j hj).trans (g i j hj)

noncomputable def step (F : State K I → State K I) (a : I → K)
    (x : State K I) : State K I :=
  fun i => PowerSeries.C (a i)+integrate (F x i)

theorem step_improves (F : State K I → State K I) (hF : Causal F)
    (a : I → K) {n : Nat} {x y : State K I}
    (h : Agree n x y) : Agree (n+1) (step F a x) (step F a y) := by
  intro i m hm
  cases m with
  | zero => simp [step]
  | succ m =>
    have hh := hF n x y h i m (by omega)
    simp [step,hh]

noncomputable def iter (F : State K I → State K I) (a : I → K) :
    Nat → State K I
  | 0 => fun i => PowerSeries.C (a i)
  | n+1 => step F a (iter F a n)

theorem adjacent (F : State K I → State K I) (hF : Causal F)
    (a : I → K) (n : Nat) : Agree n (iter F a n) (iter F a (n+1)) := by
  induction n with
  | zero => intro i m hm; omega
  | succ n ih => exact step_improves F hF a ih

theorem stable (F : State K I → State K I) (hF : Causal F)
    (a : I → K) {n m : Nat} (h : n≤m) :
    Agree n (iter F a n) (iter F a m) := by
  induction m,h using Nat.le_induction with
  | base => intro i j hj; rfl
  | succ m hm ih => exact agree_trans ih (agree_mono (adjacent F hF a m) hm)

noncomputable def solution (F : State K I → State K I) (a : I → K) : State K I :=
  fun i => PowerSeries.mk fun n => coeff n (iter F a (n+1) i)

theorem solution_agrees (F : State K I → State K I) (hF : Causal F)
    (a : I → K) (n : Nat) : Agree n (solution F a) (iter F a n) := by
  intro i m hm
  rw [solution,PowerSeries.coeff_mk]
  exact stable F hF a (show m+1≤n by omega) i m (by omega)

theorem solution_fixed (F : State K I → State K I) (hF : Causal F)
    (a : I → K) : solution F a=step F a (solution F a) := by
  funext i
  ext m
  have hh := step_improves F hF a (solution_agrees F hF a m) i m (by omega)
  have hs := solution_agrees F hF a (m+1) i m (by omega)
  exact hs.trans hh.symm

theorem solves (F : State K I → State K I) (hF : Causal F) (a : I → K) :
    ∃ x : State K I, (∀ i, coeff 0 (x i)=a i) ∧
      (∀ i, (x i).derivativeFun=F x i) := by
  let x := solution F a
  have h := solution_fixed F hF a
  refine ⟨x,?_,?_⟩
  · intro i
    have hi := congrFun h i
    change x i=step F a x i at hi
    rw [hi]
    simp [step]
  · intro i
    have hi := congrFun h i
    change x i=step F a x i at hi
    calc
      (x i).derivativeFun=(step F a x i).derivativeFun := congrArg _ hi
      _ = F x i := by
        simp [step,PowerSeries.derivativeFun_add,PowerSeries.derivativeFun_C,
          derivative_integrate]

end Brent.Paper2.Ambient.QSeriesODE
