import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

/-! The exact eight graph entries of graph162.json used by the
vertex relation, in their original column-strided order (4*j+i).
The two column pairs have separate common denominators. This
removes unnecessary graph-independent factors before checking. -/
namespace Brent.Paper2.Nonlinear.Vertex
open scoped BigOperators
variable {R : Type*} [CommRing R]

structure Base (R : Type*) where
  A : R
  T : R
  z : R
  y : R

namespace Base

def q (b : Base R) := (b.A+b.T)^2
def k (b : Base R) := b.A+b.T^2
def f (b : Base R) := ((b.T+1)*b.z+2*b.T)*((b.T+1)*b.z+2)
def D (b : Base R) := b.q*b.f-4*b.T*(b.A+1)*b.k*b.y*(b.z+2)
def B (b : Base R) := 4*b.A*b.T*b.y-b.q*b.z
def N (b : Base R) := 4*b.T*(b.A+1)*b.k*b.y*(b.z+2)*b.B
def W (b : Base R) := ((b.A-b.T)*b.z+2*b.A)*((b.A-b.T)*b.z-2*b.T)
def F (b : Base R) := -b.q*b.f+4*b.A*b.T*(b.T+1)^2*b.y*(b.z+2)
def G (b : Base R) := (b.A-b.T)^2*b.y*(b.z+2)-b.q

def L0 (b : Base R) := 8*b.T*(b.A+1)*b.q*b.D
def L1 (b : Base R) := 32*b.T^2*b.y*(b.A+1)*(b.z+2)*b.k*b.B
def L (b : Base R) (j : Fin 4) := if j.val<2 then b.L0 else b.L1
def M (b : Base R) := b.z*b.A*b.T*(b.A+1)*b.k

def E (b : Base R) : Matrix (Fin 2) (Fin 4) R :=
  !![(b.A-b.T)*b.f*b.B*(b.A+1)*b.q, -b.k*(b.T+1)*b.B*b.D,
     b.z*b.F*b.k*b.B,4*b.T^2*b.y*(b.A+1)*(b.z+2)*b.B*b.z*(b.A-b.T)*(b.T+1);
     -4*b.T*b.y*(b.T+1)*b.W*(b.A+1)*b.q,4*b.T*b.y*(b.A-b.T)*b.k*b.D,
     -4*b.T*b.y*(b.z+2)*b.k*b.B*b.z*(b.A-b.T)*(b.T+1),
     -16*b.T^3*b.y*(b.A+1)*b.z*b.G]

def perm (j : Fin 4) : Fin 4 := ![1,0,3,2] j

theorem denom_pair (b : Base R) (j : Fin 4) : b.L (perm j)=b.L j := by
  fin_cases j <;> rfl

def w (b : Base R) : Fin 4 → R :=
  ![b.A*b.T*(b.A+1)^2*(b.z+2),
    -b.T*b.k^2*(b.z+2),-b.A*b.k^2*(b.z+2),
    b.T^2*(b.A+1)^2*(b.z+2)]

def Eprime (b : Base R) : Matrix (Fin 2) (Fin 4) R :=
  fun i j => if i=0 then b.A*b.w j*b.E 1 (perm j)
    else -b.w j*b.E 0 (perm j)

/-- The primitive graph matrix: the original cleared U adj(Q)
equals this matrix times 4*T*(A+1)^2*(A+T^2)^2. -/
def X (b : Base R) : Matrix (Fin 2) (Fin 2) R :=
  !![-b.B*b.F,4*b.A*b.T*b.y*(b.A-b.T)*(b.T+1)*(b.z+2)*b.B;
     4*b.T*b.y*(b.A-b.T)*(b.T+1)*(b.z+2)*b.B,-16*b.A*b.T^2*b.y*b.G]

def P (b : Base R) : Matrix (Fin 2) (Fin 2) R :=
  !![(b.A+1)*(b.A-b.T)*(b.N-b.q*b.z*b.D),
      b.q*b.z*b.D*b.k*(b.T+1);(b.A+1)*b.N*(b.T+1),0]
def Q (b : Base R) : Matrix (Fin 2) (Fin 2) R :=
  !![4*b.A*b.T*(b.A+1)*(b.A-b.T),-4*b.A*b.T*b.k*(b.T+1);
     4*b.A*b.T*(b.A+1)*(b.T+1),4*b.T*(b.A-b.T)*b.k]
def U (b : Base R) : Matrix (Fin 2) (Fin 2) R := b.P+(b.D*b.y) • b.Q

def adj (a : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R :=
  !![a 1 1,-a 0 1;-a 1 0,a 0 0]
def det (a : Matrix (Fin 2) (Fin 2) R) : R := a 0 0*a 1 1-a 0 1*a 1 0

theorem det_eq (a : Matrix (Fin 2) (Fin 2) R) : det a=a.det :=
  (Matrix.det_fin_two a).symm

theorem primitive_binding (b : Base R) :
    b.U*adj b.Q=(4*b.T*(b.A+1)^2*b.k^2) • b.X := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [U,P,Q,adj,X,N,D,B,F,G,q,k,f,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

def h (b : Base R) := b.X 0 0+b.X 1 1
def d (b : Base R) := det b.X
def delta (b : Base R) := 4*b.d*(b.z+1)^2-b.h^2*b.z*(b.z+2)
def V (b : Base R) : Matrix (Fin 2) (Fin 2) R :=
  b.z • ((2*b.d*(b.z+1)) • (1 : Matrix (Fin 2) (Fin 2) R)-
    (b.h*(b.z+2)) • b.X)

end Base
end Brent.Paper2.Nonlinear.Vertex
