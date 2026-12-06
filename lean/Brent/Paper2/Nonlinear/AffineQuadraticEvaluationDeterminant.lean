import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact determinant transport for the six affine quadratic monomials.

An affine change of two variables acts on constants, linear terms and
quadratic terms with determinant `det(L)^4`. If its third sample is the
origin, expansion along that row deletes the constant monomial with
positive sign. The remaining five rows retain their original order.
All identities hold over an arbitrary commutative ring.
-/
namespace Brent.Paper2.Nonlinear.AffineQuadraticEvaluationDeterminant

open scoped BigOperators

variable {R : Type*} [CommRing R]

def quadraticRow (x y : R) : Fin 6 → R := ![1,x,y,x^2,x*y,y^2]

def positiveQuadraticRow (x y : R) : Fin 5 → R := ![x,y,x^2,x*y,y^2]

def sixPointEvaluation (x y : Fin 6 → R) : Matrix (Fin 6) (Fin 6) R :=
  fun i => quadraticRow (x i) (y i)

/-- Delete the central sample at row two, retaining rows zero, one,
three, four and five and the five positive-degree monomials. -/
def fivePointEvaluation (x y : Fin 6 → R) : Matrix (Fin 5) (Fin 5) R :=
  fun i => positiveQuadraticRow (x ((2 : Fin 6).succAbove i))
    (y ((2 : Fin 6).succAbove i))

/-- The coefficient matrix of `c=c₀+a*cx+t*ct`, `d=d₀+a*dx+t*dt`
in the original order `1,a,t,a²,a*t,t²`. -/
def affineChange (c₀ cx ct d₀ dx dt : R) : Matrix (Fin 6) (Fin 6) R :=
  !![1,c₀,d₀,c₀^2,c₀*d₀,d₀^2;
     0,cx,dx,2*c₀*cx,c₀*dx+cx*d₀,2*d₀*dx;
     0,ct,dt,2*c₀*ct,c₀*dt+ct*d₀,2*d₀*dt;
     0,0,0,cx^2,cx*dx,dx^2;
     0,0,0,2*cx*ct,cx*dt+ct*dx,2*dx*dt;
     0,0,0,ct^2,ct*dt,dt^2]

/-- The degree-zero, degree-one and degree-two determinant factors
are respectively one, `det(L)` and `det(L)^3`. -/
theorem affineChange_det (c₀ cx ct d₀ dx dt : R) :
    (affineChange c₀ cx ct d₀ dx dt).det=(cx*dt-ct*dx)^4 := by
  simp [affineChange,Matrix.det_succ_column_zero,Matrix.submatrix_apply,
    Fin.sum_univ_succ,Fin.succAbove,Fin.castSucc,Fin.succ]
  <;> ring

/-- The ordered roots act on the two first-column coordinates of
the same frame and its product with the original plane operator. -/
theorem root_coordinate_determinant (F B : Matrix (Fin 2) (Fin 2) R) (l m : R) :
    (F 0 0+l*F 1 0)*((F*B) 0 0+m*(F*B) 1 0)-
      ((F*B) 0 0+l*(F*B) 1 0)*(F 0 0+m*F 1 0) =
      (m-l)*F.det*B 1 0 := by
  simp [Matrix.det_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  <;> ring

theorem sixPointEvaluation_affine (x y : Fin 6 → R)
    (c₀ cx ct d₀ dx dt : R) :
    sixPointEvaluation (fun i => c₀+x i*cx+y i*ct)
      (fun i => d₀+x i*dx+y i*dt) =
      sixPointEvaluation x y*affineChange c₀ cx ct d₀ dx dt := by
  ext i j
  fin_cases j <;>
    simp [sixPointEvaluation,quadraticRow,affineChange,Matrix.mul_apply,
      Fin.sum_univ_succ] <;> ring

theorem sixPointEvaluation_affine_det (x y : Fin 6 → R)
    (c₀ cx ct d₀ dx dt : R) :
    (sixPointEvaluation (fun i => c₀+x i*cx+y i*ct)
      (fun i => d₀+x i*dx+y i*dt)).det =
      (cx*dt-ct*dx)^4*(sixPointEvaluation x y).det := by
  rw [sixPointEvaluation_affine,Matrix.det_mul,affineChange_det,mul_comm]

/-- Row two is `[1,0,0,0,0,0]`, so its column-zero cofactor has
positive sign and is exactly the ordered five-point evaluation. -/
theorem center_cofactor (x y : Fin 6 → R) (hx : x 2=0) (hy : y 2=0) :
    (fivePointEvaluation x y).det=(sixPointEvaluation x y).det := by
  have hminor : (sixPointEvaluation x y).submatrix (2 : Fin 6).succAbove Fin.succ =
      fivePointEvaluation x y := by
    ext i j
    fin_cases j <;> rfl
  symm
  rw [← hminor,Matrix.det_succ_row _ (2 : Fin 6)]
  norm_num [Fin.sum_univ_succ,sixPointEvaluation,quadraticRow,hx,hy]

/-- Exact passage from the original six-column interpolation matrix
to five centered root-coordinate evaluations. -/
theorem fivePointEvaluation_affine_det (x y : Fin 6 → R)
    (c₀ cx ct d₀ dx dt : R)
    (hc : c₀+x 2*cx+y 2*ct=0) (hd : d₀+x 2*dx+y 2*dt=0) :
    (fivePointEvaluation (fun i => c₀+x i*cx+y i*ct)
      (fun i => d₀+x i*dx+y i*dt)).det =
      (cx*dt-ct*dx)^4*(sixPointEvaluation x y).det :=
  (center_cofactor _ _ hc hd).trans
    (sixPointEvaluation_affine_det x y c₀ cx ct d₀ dx dt)

end Brent.Paper2.Nonlinear.AffineQuadraticEvaluationDeterminant
