import Brent.Paper2.Nonlinear.DonorPolynomialData
import Brent.Paper2.Spectral.CanonicalTargets
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Polynomial coordinates for the two graph variables of the original
donor. The four source parameters remain in the coefficient field.
This separates coefficient verification from evaluation at the physical
graph coordinates, without imposing an open-domain hypothesis. -/
namespace Brent.Paper2.Nonlinear.DonorGraphPolynomial
open PhysicalSource DonorPolynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

abbrev Bivariate := Polynomial (Polynomial K)
abbrev MatrixPolynomial := Matrix (Fin 4) (Fin 4) (Bivariate (K := K))

def constant (a : K) : Bivariate (K := K) := Polynomial.C (Polynomial.C a)
def zVar : Bivariate (K := K) := Polynomial.C Polynomial.X
def wVar : Bivariate (K := K) := Polynomial.X

def graphG0 (b : Base K) : Bivariate (K := K) :=
  (constant b.A-constant b.T)^2*zVar*(zVar+2)-4*constant b.A*constant b.T
def graphG (b : Base K) : Bivariate (K := K) :=
  graphG0 b+(constant b.A+1)*constant (k b)*wVar*(zVar+2)
def graphF (b : Base K) : Bivariate (K := K) :=
  ((constant b.T+1)*zVar+2*constant b.T)*((constant b.T+1)*zVar+2)
def graphW (b : Base K) : Bivariate (K := K) :=
  ((constant b.A-constant b.T)*zVar+2*constant b.A)*
    ((constant b.A-constant b.T)*zVar-2*constant b.T)
def graphL (b : Base K) : Bivariate (K := K) :=
  (constant b.A-constant b.T)^2*(wVar+zVar)*(zVar+2)-4*constant b.A*constant b.T

def rowWeights (b : Base K) : Fin 4 → Bivariate (K := K) :=
  ![graphG b*(zVar+1),zVar+1,
    (wVar+zVar)*(zVar+1)*(zVar+2),wVar*(zVar+1)*(zVar+2)]

def diagonalGraph (b : Base K) (h : Fin 4) : Fin 4 → Bivariate (K := K) :=
  let A := constant b.A; let T := constant b.T
  let z := zVar (K := K); let w := wVar (K := K)
  let u := constant ((b.s+b.r)*(b.s*b.r+1))
  if h=0 then
    ![-A*w*(A-T)*u*(z+1)*graphF b,
      -A*w*(T+1)*u*(z+1),
      A*z*u*(z+1)*((T+1)^2*w*(z+2)-4*T),
      A*w*z*(A-T)*(T+1)*u*(z+1)*(z+2)]
  else if h=1 then
    ![(T+1)*u*(w+z)*(z+1)*graphW b,
      (A-T)*u*(w+z)*(z+1),
      -z*(A-T)*(T+1)*u*(w+z)*(z+1)*(z+2),
      -z*u*(z+1)*graphL b]
  else if h=2 then
    ![-A*w*(A+T)*u*graphF b,A*w*(T-1)*u,
      -A*z*u*((T-1)^2*w*(z+2)-4*T*(z+1)^2),
      -A*w*z*(A+T)*(T-1)*u*(z+2)]
  else
    ![-(T-1)*u*(w+z)*graphW b,(A+T)*u*(w+z),
      -z*(A+T)*(T-1)*u*(w+z)*(z+2),
      -z*u*(graphL b+4*A*T*w*(z+2))]

def matrix (b : Base K) (h : Fin 4) : MatrixPolynomial (K := K) :=
  fun i j => rowWeights b i*constant (smallH b h i j)-
    if i=j then diagonalGraph b h i else 0

def adjugate (M : MatrixPolynomial (K := K)) : MatrixPolynomial (K := K) :=
  fun i j => SmallDet.det4 (fun r c =>
    if r=j then if c=i then 1 else 0 else M r c)

def nextBase (b : Base K) (h : Fin 4) : Base K :=
  if h.val<2 then b else flip b

def word (b : Base K) (h k : Fin 4) : MatrixPolynomial (K := K) :=
  matrix b h*adjugate (matrix (nextBase b h) 1)*matrix (nextBase b h) k

def coefficient (p : Bivariate (K := K)) (wDegree zDegree : Nat) : K :=
  (p.coeff wDegree).coeff zDegree

def evaluation (z w : K) : Bivariate (K := K) →+* K :=
  Polynomial.eval₂RingHom (Polynomial.evalRingHom z) w

@[simp] theorem evaluation_constant (z w a : K) :
    evaluation z w (constant a)=a := by
  simp [evaluation,constant]

@[simp] theorem evaluation_zVar (z w : K) :
    evaluation z w zVar=z := by
  simp [evaluation,zVar]

@[simp] theorem evaluation_wVar (z w : K) :
    evaluation z w wVar=w := by
  simp [evaluation,wVar]

set_option Elab.async false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
set_option maxHeartbeats 400000

@[simp] theorem evaluation_graphG0 (b : Base K) :
    evaluation b.z b.w (graphG0 b)=G0 b := by
  simp only [graphG0,G0,(map_add (evaluation b.z b.w)),(map_sub (evaluation b.z b.w)),(map_mul (evaluation b.z b.w)),(map_neg (evaluation b.z b.w)),(map_pow (evaluation b.z b.w)),(map_ofNat (evaluation b.z b.w)),(map_one (evaluation b.z b.w)),(map_zero (evaluation b.z b.w)),
    evaluation_constant,evaluation_zVar,evaluation_wVar]

@[simp] theorem evaluation_graphG (b : Base K) :
    evaluation b.z b.w (graphG b)=G b := by
  simp only [graphG,G,(map_add (evaluation b.z b.w)),(map_sub (evaluation b.z b.w)),(map_mul (evaluation b.z b.w)),(map_neg (evaluation b.z b.w)),(map_pow (evaluation b.z b.w)),(map_ofNat (evaluation b.z b.w)),(map_one (evaluation b.z b.w)),(map_zero (evaluation b.z b.w)),
    evaluation_constant,evaluation_zVar,evaluation_wVar,evaluation_graphG0]

@[simp] theorem evaluation_graphF (b : Base K) :
    evaluation b.z b.w (graphF b)=f b := by
  simp only [graphF,f,(map_add (evaluation b.z b.w)),(map_sub (evaluation b.z b.w)),(map_mul (evaluation b.z b.w)),(map_neg (evaluation b.z b.w)),(map_pow (evaluation b.z b.w)),(map_ofNat (evaluation b.z b.w)),(map_one (evaluation b.z b.w)),(map_zero (evaluation b.z b.w)),
    evaluation_constant,evaluation_zVar,evaluation_wVar]

@[simp] theorem evaluation_graphW (b : Base K) :
    evaluation b.z b.w (graphW b)=W b := by
  simp only [graphW,W,(map_add (evaluation b.z b.w)),(map_sub (evaluation b.z b.w)),(map_mul (evaluation b.z b.w)),(map_neg (evaluation b.z b.w)),(map_pow (evaluation b.z b.w)),(map_ofNat (evaluation b.z b.w)),(map_one (evaluation b.z b.w)),(map_zero (evaluation b.z b.w)),
    evaluation_constant,evaluation_zVar,evaluation_wVar]

@[simp] theorem evaluation_graphL (b : Base K) :
    evaluation b.z b.w (graphL b)=L b := by
  simp only [graphL,L,(map_add (evaluation b.z b.w)),(map_sub (evaluation b.z b.w)),(map_mul (evaluation b.z b.w)),(map_neg (evaluation b.z b.w)),(map_pow (evaluation b.z b.w)),(map_ofNat (evaluation b.z b.w)),(map_one (evaluation b.z b.w)),(map_zero (evaluation b.z b.w)),
    evaluation_constant,evaluation_zVar,evaluation_wVar]

@[simp] theorem evaluation_rowWeights (b : Base K) (i : Fin 4) :
    evaluation b.z b.w (rowWeights b i)=rowWeight b i := by
  fin_cases i <;> dsimp [rowWeights,rowWeight] <;>
    simp only [(map_add (evaluation b.z b.w)),(map_mul (evaluation b.z b.w)),(map_ofNat (evaluation b.z b.w)),(map_one (evaluation b.z b.w)),
      evaluation_graphG,evaluation_zVar,evaluation_wVar]

@[simp] theorem evaluation_diagonalGraph (b : Base K) (h i : Fin 4) :
    evaluation b.z b.w (diagonalGraph b h i)=graphPoly b h i := by
  fin_cases h <;> fin_cases i <;> dsimp [diagonalGraph,graphPoly] <;>
    simp only [(map_add (evaluation b.z b.w)),(map_sub (evaluation b.z b.w)),(map_mul (evaluation b.z b.w)),(map_neg (evaluation b.z b.w)),(map_pow (evaluation b.z b.w)),(map_ofNat (evaluation b.z b.w)),(map_one (evaluation b.z b.w)),
      evaluation_graphF,evaluation_graphW,evaluation_graphL,
      evaluation_constant,evaluation_zVar,evaluation_wVar]

theorem evaluation_matrix (b : Base K) (h : Fin 4) :
    (matrix b h).map (evaluation b.z b.w)=P b h := by
  ext i j
  by_cases hij : i=j <;>
    simp only [matrix,P,Matrix.map_apply,hij,ite_true,ite_false,(map_sub (evaluation b.z b.w)),(map_mul (evaluation b.z b.w)),
      (map_zero (evaluation b.z b.w)),evaluation_rowWeights,evaluation_constant,evaluation_diagonalGraph]

theorem adjugate_eq (M : MatrixPolynomial (K := K)) :
    adjugate M=M.adjugate := by
  apply Matrix.ext
  intro i j
  rw [adjugate,SmallDet.det4_eq,Matrix.adjugate_apply]
  apply congrArg Matrix.det
  apply Matrix.ext
  intro r c
  by_cases h : r=j <;> simp [Matrix.updateRow,h,Pi.single_apply,eq_comm]

theorem evaluation_adjugate (z w : K) (M : MatrixPolynomial (K := K)) :
    (adjugate M).map (evaluation z w)=
      Spectral.CanonicalTargets.adj4 (M.map (evaluation z w)) := by
  rw [adjugate_eq,Spectral.CanonicalTargets.adj4_eq]
  exact (evaluation z w).map_adjugate M

theorem evaluation_word (b : Base K) (h k : Fin 4) :
    (word b h k).map (evaluation b.z b.w)=
      P b h*Spectral.CanonicalTargets.adj4 (P (nextBase b h) 1)*
        P (nextBase b h) k := by
  have hz : (nextBase b h).z=b.z := by unfold nextBase; split <;> rfl
  have hw : (nextBase b h).w=b.w := by unfold nextBase; split <;> rfl
  rw [word,Matrix.map_mul,Matrix.map_mul,evaluation_adjugate,evaluation_matrix]
  rw [← hz,← hw,evaluation_matrix,evaluation_matrix]

end
end Brent.Paper2.Nonlinear.DonorGraphPolynomial
