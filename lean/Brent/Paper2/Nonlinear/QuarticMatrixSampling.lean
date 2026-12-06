import Brent.Paper2.Nonlinear.QuarticCoefficientSampling
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Exact quartic interpolation for vector and matrix valued polynomials.
Only the two source coordinates will be sampled in the physical applications;
their graph coefficients remain arbitrary. -/
namespace Brent.Paper2.Nonlinear.QuarticMatrixSampling
open scoped BigOperators
variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

def nodes : Fin 5 → K := ![0,1,-1,2,-2]

def quadratic (c : Fin 3 → V) (x : K) : V :=
  c 0+x • c 1+x^2 • c 2

def quartic (c : Fin 5 → V) (x : K) : V :=
  c 0+x • c 1+x^2 • c 2+x^3 • c 3+x^4 • c 4

def Quadratic (f : K → V) : Prop :=
  ∃ c : Fin 3 → V, ∀ x, f x=quadratic c x

def Quartic (f : K → V) : Prop :=
  ∃ c : Fin 5 → V, ∀ x, f x=quartic c x

def coefficientsOfThree (f : K → V) : Fin 3 → V :=
  ![f 0,(2 : K)⁻¹ • (f 1-f (-1)),
    (2 : K)⁻¹ • (f 1+f (-1)-(2 : K) • f 0)]

def weights (x : K) : Fin 5 → K :=
  ![6*(x-1)*(x+1)*(x-2)*(x+2),
    -4*x*(x+1)*(x-2)*(x+2),
    -4*x*(x-1)*(x-2)*(x+2),
    x*(x-1)*(x+1)*(x+2),
    x*(x-1)*(x+1)*(x-2)]

theorem interpolation (c : Fin 5 → V) (x : K) :
    (24 : K) • quartic c x=
      ∑ i : Fin 5, weights x i • quartic c (nodes (K := K) i) := by
  simp [quartic,weights,nodes,Fin.sum_univ_succ] <;> module

theorem quadratic_add {f g : K → V} (hf : Quadratic f) (hg : Quadratic g) :
    Quadratic (fun x => f x+g x) := by
  rcases hf with ⟨c,hc⟩
  rcases hg with ⟨d,hd⟩
  refine ⟨fun i => c i+d i,?_⟩
  intro x
  change f x + g x = _
  rw [hc x,hd x]
  simp only [quadratic,smul_add]
  module

theorem quadratic_smul (a : K) {f : K → V} (hf : Quadratic f) :
    Quadratic (fun x => a • f x) := by
  rcases hf with ⟨c,hc⟩
  refine ⟨fun i => a • c i,?_⟩
  intro x
  change a • f x = _
  rw [hc x]
  simp only [quadratic,smul_add,smul_smul]
  module

theorem quartic_add {f g : K → V} (hf : Quartic f) (hg : Quartic g) :
    Quartic (fun x => f x+g x) := by
  rcases hf with ⟨c,hc⟩
  rcases hg with ⟨d,hd⟩
  refine ⟨fun i => c i+d i,?_⟩
  intro x
  change f x + g x = _
  rw [hc x,hd x]
  simp only [quartic,smul_add]
  module

theorem quartic_smul (a : K) {f : K → V} (hf : Quartic f) :
    Quartic (fun x => a • f x) := by
  rcases hf with ⟨c,hc⟩
  refine ⟨fun i => a • c i,?_⟩
  intro x
  change a • f x = _
  rw [hc x]
  simp only [quartic,smul_add,smul_smul]
  module

def smulCoefficients (c : Fin 3 → K) (d : Fin 3 → V) : Fin 5 → V :=
  ![c 0 • d 0,c 0 • d 1+c 1 • d 0,
    c 0 • d 2+c 1 • d 1+c 2 • d 0,
    c 1 • d 2+c 2 • d 1,c 2 • d 2]

theorem quadratic_smul_quadratic (c : Fin 3 → K) (d : Fin 3 → V) (x : K) :
    quadratic c x • quadratic d x=quartic (smulCoefficients c d) x := by
  simp [quadratic,quartic,smulCoefficients,add_smul,smul_add,smul_smul,
    smul_eq_mul] <;> module

theorem quartic_of_smul {f : K → K} {g : K → V}
    (hf : Quadratic f) (hg : Quadratic g) :
    Quartic (fun x => f x • g x) := by
  rcases hf with ⟨c,hc⟩
  rcases hg with ⟨d,hd⟩
  refine ⟨smulCoefficients c d,?_⟩
  intro x
  change f x • g x = _
  rw [hc x,hd x]
  exact quadratic_smul_quadratic c d x

theorem quadratic_entry {m n : Type*} {f : K → Matrix m n K}
    (hf : Quadratic f) (i : m) (j : n) :
    Quadratic (fun x => f x i j) := by
  rcases hf with ⟨c,hc⟩
  refine ⟨fun k => c k i j,?_⟩
  intro x
  change f x i j = _
  rw [hc x]
  simp only [quadratic,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]

def productCoefficients {n : Type*} [Fintype n]
    (c d : Fin 3 → Matrix n n K) : Fin 5 → Matrix n n K :=
  ![c 0*d 0,c 0*d 1+c 1*d 0,
    c 0*d 2+c 1*d 1+c 2*d 0,
    c 1*d 2+c 2*d 1,c 2*d 2]

theorem quadratic_mul_quadratic {n : Type*} [Fintype n]
    (c d : Fin 3 → Matrix n n K) (x : K) :
    quadratic c x*quadratic d x=quartic (productCoefficients c d) x := by
  simp [quadratic,quartic,productCoefficients,Matrix.add_mul,Matrix.mul_add,
    Matrix.smul_mul,Matrix.mul_smul,smul_add,smul_smul] <;> module

theorem quartic_of_mul {n : Type*} [Fintype n] {f g : K → Matrix n n K}
    (hf : Quadratic f) (hg : Quadratic g) :
    Quartic (fun x => f x*g x) := by
  rcases hf with ⟨c,hc⟩
  rcases hg with ⟨d,hd⟩
  refine ⟨productCoefficients c d,?_⟩
  intro x
  change f x * g x = _
  rw [hc x,hd x]
  exact quadratic_mul_quadratic c d x

theorem zero_of_samples {f : K → V} (hf : Quartic f)
    (h : ∀ i : Fin 5, f (nodes i)=0) (x : K) : f x=0 := by
  rcases hf with ⟨c,hc⟩
  have hz : (24 : K) • f x=0 := by
    rw [hc x,interpolation]
    simp only [← hc,h,smul_zero,Finset.sum_const_zero]
  have hn : (24 : K)≠0 := by norm_num
  have hh := congrArg (fun v : V => (24 : K)⁻¹ • v) hz
  simpa only [smul_smul,inv_mul_cancel₀ hn,one_smul,smul_zero] using hh

theorem zero_of_separate_quartic (f : K → K → V)
    (hx : ∀ y, Quartic (fun x => f x y))
    (hy : ∀ x, Quartic (fun y => f x y))
    (h : ∀ i j : Fin 5, f (nodes i) (nodes j)=0) (x y : K) :
    f x y=0 := by
  apply zero_of_samples (hx y)
  intro i
  exact zero_of_samples (hy (nodes i)) (h i) y

end Brent.Paper2.Nonlinear.QuarticMatrixSampling
