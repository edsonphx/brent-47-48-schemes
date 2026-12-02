import Brent.Paper2.Nonlinear.EvenPencilFrameDeterminant
import Brent.Paper2.Nonlinear.PhysicalSource
import Brent.Paper2.Nonlinear.SmallDet

/-! The original even source coefficients with their common diagonal factors
removed. The two independent top-row directions split off the pencil variables
before the determinant is formed. No source coordinate is specialized. -/
namespace Brent.Paper2.Nonlinear.DonorPolynomial
open PhysicalSource
variable {K : Type*} [Field K] [CharZero K]

def smallH0 (b : Base K) : M4 (K := K) :=
  let A := b.A; let T := b.T; let s := b.s; let r := b.r
  let k := A+T^2
  !![2*r*(s-1)*(A*s+T),2*A*r*(T+r)*(s-1),-r*(s-1),0;
     -2*s*(r+1)*(A*s+T),-2*A*s*(T+r)*(r+1),s*(r+1),0;
     4*r*s*(A+1)*(A-T)*k*(s-1),4*A*r*s*(A+1)*k*(T+1)*(r+1),
     -2*(A^2*r*s-A^2*r+A*T^2*r^2*s+A*T^2*r*s+A*T*r^2*s+
       A*T*r*s^2+A*T*r+A*T*s+A*r*s+A*s-T^2*r*s^2+T^2*r*s),
     2*A*r*(A*T*r*s+A*T+A*r+A*s+T^2*r+T^2*s+T*r*s+T);
     4*s^2*(A+1)*(A-T)*k*(r+1),-4*A*r*s*(A+1)*k*(T+1)*(s-1),
     2*s*(-A^2*r-A^2+A*T^2*r*s-A*T^2*r+A*s-A+T^2*r*s+T^2*s),
     -2*A*(A*T*r*s^2+A*T*s+A*r^2*s+A*r*s^2-T^2*r-T^2*s-T*r^2*s-T*r)]

def smallH1 (b : Base K) : M4 (K := K) :=
  let A := b.A; let T := b.T; let s := b.s; let r := b.r
  let k := A+T^2
  !![-2*s*(r+1)*(T*r+1),2*r*(A+T*s)*(r+1),0,r*(r+1);
     -2*s*(s-1)*(T*r+1),2*r*(A+T*s)*(s-1),0,r*(s-1);
     4*r*s*(A+1)*k*(T+1)*(s-1),-4*r*s*(A+1)*(A-T)*k*(r+1),
     2*(A*T*r^2*s+A*T*r+A*r+A*s-T^2*r^2*s-T^2*r*s^2-T*r*s^2-T*s),
     -2*r*(A^2*r*s+A^2*s+A*T^2*s-A*T^2+A*r*s-A*r-T^2*r-T^2);
     4*s^2*(A+1)*k*(T+1)*(r+1),4*r*s*(A+1)*(A-T)*k*(s-1),
     -2*s*(A*T*r*s+A*T+A*r+A*s+T^2*r+T^2*s+T*r*s+T),
     -2*(-A^2*r*s^2+A^2*r*s+A*T^2*r*s+A*T^2*s+A*T*r^2*s+
       A*T*r*s^2+A*T*r+A*T*s+A*r^2*s+A*r*s+T^2*r*s-T^2*r)]

end Brent.Paper2.Nonlinear.DonorPolynomial

namespace Brent.Paper2.Nonlinear.PhysicalSource
open DonorPolynomial
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]

def evenRow (b : Base K) : Fin 4 → K := ![(b.A+1)*k b,k b,1,b.T]
def evenColumn (b : Base K) : Fin 4 → K := ![b.A,k b,b.A*k b,b.A+1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- The original rational coefficients, with only constant scalar clearing. -/
theorem H_reduced_factor (b : Base K) (x y : K) :
    x • H0 b+y • H1 b = (8 : K)⁻¹ •
      (Matrix.diagonal (evenRow b)*(x • smallH0 b+y • smallH1 b)*
        Matrix.diagonal (evenColumn b)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H0,H1,smallH0,smallH1,evenRow,evenColumn,k,
      Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.add_apply,
      Matrix.smul_apply,smul_eq_mul] <;> ring

def evenRowDirections (b : Base K) : M4 (K := K) :=
  !![b.r*(b.s-1),b.r+1,0,0;
    -b.s*(b.r+1),b.s-1,0,0;
    0,0,1,0;
    0,0,0,1]

def evenPencilCore (b : Base K) (x y : K) : M4 (K := K) :=
  !![2*(b.A*b.s+b.T),2*b.A*(b.T+b.r),-1,0;
    -2*b.s*(b.T*b.r+1),2*b.r*(b.A+b.T*b.s),0,b.r;
    x*smallH0 b 2 0+y*smallH1 b 2 0,
    x*smallH0 b 2 1+y*smallH1 b 2 1,
    x*smallH0 b 2 2+y*smallH1 b 2 2,
    x*smallH0 b 2 3+y*smallH1 b 2 3;
    x*smallH0 b 3 0+y*smallH1 b 3 0,
    x*smallH0 b 3 1+y*smallH1 b 3 1,
    x*smallH0 b 3 2+y*smallH1 b 3 2,
    x*smallH0 b 3 3+y*smallH1 b 3 3]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Split the two independent top-row directions before any cofactor expansion. -/
theorem reduced_even_factor (b : Base K) (x y : K) :
    x • smallH0 b+y • smallH1 b =
      evenRowDirections b*Matrix.diagonal (![x,y,1,1] : Fin 4 → K)*
        evenPencilCore b x y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [evenRowDirections,evenPencilCore,smallH0,smallH1,
      Matrix.mul_apply,Matrix.mul_diagonal,Matrix.vecMul_diagonal,Matrix.add_apply,
      Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_four] <;> ring

theorem evenRowDirections_det (b : Base K) :
    (evenRowDirections b).det=(b.s+b.r)*(b.s*b.r+1) := by
  rw [← SmallDet.det4_eq]
  simp [evenRowDirections,SmallDet.det4,SmallDet.det3,Matrix.submatrix_apply,
    Fin.sum_univ_four,Fin.succAbove,Fin.succ,Fin.castSucc] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- The remaining determinant is quadratic in the two pencil coordinates. -/
theorem evenPencilCore_det (b : Base K) (x y : K) :
    (evenPencilCore b x y).det =
      16*b.A^2*b.T^2*(b.s+b.r)^3*(b.s*b.r+1)^3*
        ((b.A-b.T)*x+(b.T+1)*y)*(b.A*(b.T+1)*x-(b.A-b.T)*y) := by
  rw [← SmallDet.det4_eq]
  simp [evenPencilCore,smallH0,smallH1,SmallDet.det4,SmallDet.det3,
    Matrix.submatrix_apply,Fin.sum_univ_four,Fin.succAbove,
    Fin.succ,Fin.castSucc] <;> ring

end Brent.Paper2.Nonlinear.PhysicalSource

namespace Brent.Paper2.Nonlinear.PhysicalSource
open DonorPolynomial
variable {K : Type*} [Field K] [CharZero K]

/-- The paired frame of the original reduced physical even pencil. -/
def evenPencilFrame (b : Base K) : EvenPencilFrame.Data K where
  p := b.r*(b.s-1)
  q := b.r+1
  t := b.s*(b.r+1)
  v := b.s-1
  r := b.r
  s := b.s
  a := b.A*b.s+b.T
  b := b.A+b.T*b.s
  c := b.s*(b.T*b.r+1)
  d := b.A*(b.T+b.r)
  scale := (b.A+1)*k b

theorem evenPencilFrame_volume (b : Base K) :
    EvenPencilFrame.volume (evenPencilFrame b) = (b.s+b.r)*(b.s*b.r+1) := by
  dsimp [EvenPencilFrame.volume,evenPencilFrame]
  ring

theorem evenPencilFrame_energy (b : Base K) :
    EvenPencilFrame.energy (evenPencilFrame b) =
      b.A*b.T*(b.s+b.r)*(b.s*b.r+1) := by
  dsimp [EvenPencilFrame.energy,evenPencilFrame,k]
  ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Bind the compact paired frame to every entry of the original core. -/
theorem evenPencilCore_frame (b : Base K) (x y : K) :
    evenPencilCore b x y = EvenPencilFrame.core (evenPencilFrame b)
      ((b.A-b.T)*x+(b.T+1)*y) (b.A*(b.T+1)*x-(b.A-b.T)*y) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [evenPencilCore,smallH0,smallH1,EvenPencilFrame.core,
      evenPencilFrame,k] <;> ring

end Brent.Paper2.Nonlinear.PhysicalSource
