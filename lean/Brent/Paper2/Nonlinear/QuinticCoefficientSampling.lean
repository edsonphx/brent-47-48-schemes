import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Six fixed integer samples determine every polynomial of degree at most
five. The interpolation identity is denominator-free over any commutative
ring; only the zero tests use characteristic zero and an integral domain. -/
namespace Brent.Paper2.Nonlinear.QuinticCoefficientSampling
open scoped BigOperators
variable {K : Type*} [CommRing K]

def nodes : Fin 6 → K := ![0,1,-1,2,-2,3]

def evaluate (c : Fin 6 → K) (x : K) : K :=
  c 0+c 1*x+c 2*x^2+c 3*x^3+c 4*x^4+c 5*x^5

def weights (x : K) : Fin 6 → K :=
  ![-10*(x-1)*(x+1)*(x-2)*(x+2)*(x-3),
    10*x*(x+1)*(x-2)*(x+2)*(x-3),
    5*x*(x-1)*(x-2)*(x+2)*(x-3),
    -5*x*(x-1)*(x+1)*(x+2)*(x-3),
    -x*(x-1)*(x+1)*(x-2)*(x-3),
    x*(x-1)*(x+1)*(x-2)*(x+2)]

theorem evaluate_eq_sum (c : Fin 6 → K) (x : K) :
    evaluate c x=∑ i : Fin 6,c i*x^i.val := by
  simp [evaluate,Fin.sum_univ_succ]
  ring

/-- Cleared Lagrange interpolation, with common denominator 120. -/
theorem interpolation (c : Fin 6 → K) (x : K) :
    120*evaluate c x=
      ∑ i : Fin 6,weights x i*evaluate c (nodes i) := by
  simp [evaluate,weights,nodes,Fin.sum_univ_succ]
  ring

def evaluateTwo (c : Fin 6 → Fin 6 → K) (x y : K) : K :=
  evaluate (fun i => evaluate (c i) y) x

theorem evaluateTwo_swap (c : Fin 6 → Fin 6 → K) (x y : K) :
    evaluateTwo c x y=evaluateTwo (fun i j => c j i) y x := by
  simp only [evaluateTwo,evaluate]
  ring

variable [IsDomain K] [CharZero K]

theorem zero_of_samples (c : Fin 6 → K)
    (h : ∀ i : Fin 6,evaluate c (nodes i)=0) (x : K) :
    evaluate c x=0 := by
  have hz : 120*evaluate c x=0 := by
    rw [interpolation]
    simp only [h,mul_zero,Finset.sum_const_zero]
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

/-- Thirty-six exact samples suffice when each variable has degree at most
five. The coefficient array is arbitrary; no samples of other variables
or specialization of a rational inverse is involved. -/
theorem zero_of_grid (c : Fin 6 → Fin 6 → K)
    (h : ∀ i j : Fin 6,evaluateTwo c (nodes i) (nodes j)=0) (x y : K) :
    evaluateTwo c x y=0 := by
  apply zero_of_samples
  intro i
  change evaluateTwo c (nodes i) y=0
  rw [evaluateTwo_swap]
  apply zero_of_samples
  intro j
  change evaluateTwo (fun a b => c b a) (nodes j) (nodes i)=0
  rw [evaluateTwo_swap]
  exact h i j

end Brent.Paper2.Nonlinear.QuinticCoefficientSampling
