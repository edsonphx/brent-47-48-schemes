import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

/-! Universal identities from the recovered even/canonical_lemma.py.
The trace-half scalar is explicit, so the quadratic identity uses
no division by two. All coefficients are symbolic. -/
namespace Brent.Paper2.Nonlinear.SkewProduct
open scoped BigOperators
set_option maxHeartbeats 2000000
variable {R : Type*} [CommRing R]
abbrev M := Matrix (Fin 4) (Fin 4) R

def skew (k : Fin 6 → R) : M (R := R) :=
  !![0,k 0,k 1,k 2; -k 0,0,k 3,k 4; -k 1,-k 3,0,k 5; -k 2,-k 4,-k 5,0]

def pf (k : Fin 6 → R) : R := k 0*k 5-k 1*k 4+k 2*k 3
def C (k o : Fin 6 → R) : M (R := R) := skew k*skew o
def s (k o : Fin 6 → R) : R := -(∑ i, k i*o i)
def p (k o : Fin 6 → R) : R := pf k*pf o

theorem quadratic (k o : Fin 6 → R) :
    C k o*C k o-s k o • C k o+p k o • (1 : M (R := R))=0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [C,s,p,pf,skew,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply] <;> ring

theorem trace_identity (k o : Fin 6 → R) :
    Matrix.trace (C k o)=2*s k o := by
  simp [Matrix.trace,C,s,skew,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring

def g (k o : Fin 6 → R) (c : R) := 1+c*s k o+c*c*p k o
def N (k o : Fin 6 → R) (c : R) : M (R := R) :=
  (1+c*s k o) • (1 : M (R := R))-c • C k o

theorem square_rewrite (k o : Fin 6 → R) :
    C k o*C k o=s k o • C k o-p k o • (1 : M (R := R)) := by
  apply sub_eq_zero.mp
  calc
    _ = C k o*C k o-s k o • C k o+p k o • (1 : M (R := R)) := by abel
    _ = 0 := quadratic k o

theorem uniform_inverse_numerator (k o : Fin 6 → R) (c : R) :
    (1+c • C k o)*N k o c=g k o c • (1 : M (R := R)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [N,g,C,s,p,pf,skew,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply] <;> ring

theorem gradient_numerator (k o : Fin 6 → R) (c : R) :
    C k o*N k o c=C k o+(c*p k o) • (1 : M (R := R)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [N,C,s,p,pf,skew,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply] <;> ring

end Brent.Paper2.Nonlinear.SkewProduct
