import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring

/-! A paired row frame for the even source pencil.  Its four diagonal cofactors
factor before any physical source parameters or pencil directions are expanded. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Brent.Paper2.Nonlinear.EvenPencilFrame
variable {K : Type*} [CommRing K]

structure Data (K : Type*) where
  p : K
  q : K
  t : K
  v : K
  r : K
  s : K
  a : K
  b : K
  c : K
  d : K
  scale : K

def volume (f : Data K) : K := f.p*f.v+f.q*f.t
def energy (f : Data K) : K := f.r*f.a*f.b+f.c*f.d-f.r*f.s*f.scale

def matrix (f : Data K) (x y P Q : K) : Fin 4 → Fin 4 → K :=
  ![![2*f.p*f.a*x-2*f.q*f.c*y, 2*f.p*f.d*x+2*f.q*f.r*f.b*y,
      -f.p*x, f.q*f.r*y],
    ![-2*f.t*f.a*x-2*f.v*f.c*y, -2*f.t*f.d*x+2*f.v*f.r*f.b*y,
      f.t*x, f.v*f.r*y],
    ![4*f.p*f.s*f.scale*P, 4*f.q*f.r*f.s*f.scale*Q,
      -2*f.p*f.b*P-2*f.q*f.c*Q, -2*f.p*f.d*P+2*f.q*f.r*f.a*Q],
    ![4*f.t*f.s*f.scale*P, -4*f.v*f.r*f.s*f.scale*Q,
      -2*f.t*f.b*P+2*f.v*f.c*Q, -2*f.t*f.d*P-2*f.v*f.r*f.a*Q]]

def principal3 (M : Fin 4 → Fin 4 → K) (i : Fin 4) : K :=
  let j : Fin 3 → Fin 4 := i.succAbove
  M (j 0) (j 0)*M (j 1) (j 1)*M (j 2) (j 2)-
    M (j 0) (j 0)*M (j 1) (j 2)*M (j 2) (j 1)-
    M (j 0) (j 1)*M (j 1) (j 0)*M (j 2) (j 2)+
    M (j 0) (j 1)*M (j 1) (j 2)*M (j 2) (j 0)+
    M (j 0) (j 2)*M (j 1) (j 0)*M (j 2) (j 1)-
    M (j 0) (j 2)*M (j 1) (j 1)*M (j 2) (j 0)

def principal2 (M : Fin 4 → Fin 4 → K) (i j : Fin 4) : K :=
  M i i*M j j-M i j*M j i

theorem principal_zero (f : Data K) (x y P Q : K) :
    principal3 (matrix f x y P Q) 0 =
      4*volume f*energy f*P*Q*matrix f x y P Q 1 1 := by
  change (-2*f.t*f.d*x+2*f.v*f.r*f.b*y)*(-2*f.p*f.b*P-2*f.q*f.c*Q)*(-2*f.t*f.d*P-2*f.v*f.r*f.a*Q)
      -(-2*f.t*f.d*x+2*f.v*f.r*f.b*y)*(-2*f.p*f.d*P+2*f.q*f.r*f.a*Q)*(-2*f.t*f.b*P+2*f.v*f.c*Q)
      -(f.t*x)*(4*f.q*f.r*f.s*f.scale*Q)*(-2*f.t*f.d*P-2*f.v*f.r*f.a*Q)
      +(f.t*x)*(-2*f.p*f.d*P+2*f.q*f.r*f.a*Q)*(-4*f.v*f.r*f.s*f.scale*Q)
      +(f.v*f.r*y)*(4*f.q*f.r*f.s*f.scale*Q)*(-2*f.t*f.b*P+2*f.v*f.c*Q)
      -(f.v*f.r*y)*(-2*f.p*f.b*P-2*f.q*f.c*Q)*(-4*f.v*f.r*f.s*f.scale*Q) =
      4*volume f*energy f*P*Q*(-2*f.t*f.d*x+2*f.v*f.r*f.b*y)
  dsimp only [volume, energy]
  ring

theorem principal_one (f : Data K) (x y P Q : K) :
    principal3 (matrix f x y P Q) 1 =
      4*volume f*energy f*P*Q*matrix f x y P Q 0 0 := by
  change (2*f.p*f.a*x-2*f.q*f.c*y)*(-2*f.p*f.b*P-2*f.q*f.c*Q)*(-2*f.t*f.d*P-2*f.v*f.r*f.a*Q)
      -(2*f.p*f.a*x-2*f.q*f.c*y)*(-2*f.p*f.d*P+2*f.q*f.r*f.a*Q)*(-2*f.t*f.b*P+2*f.v*f.c*Q)
      -(-f.p*x)*(4*f.p*f.s*f.scale*P)*(-2*f.t*f.d*P-2*f.v*f.r*f.a*Q)
      +(-f.p*x)*(-2*f.p*f.d*P+2*f.q*f.r*f.a*Q)*(4*f.t*f.s*f.scale*P)
      +(f.q*f.r*y)*(4*f.p*f.s*f.scale*P)*(-2*f.t*f.b*P+2*f.v*f.c*Q)
      -(f.q*f.r*y)*(-2*f.p*f.b*P-2*f.q*f.c*Q)*(4*f.t*f.s*f.scale*P) =
      4*volume f*energy f*P*Q*(2*f.p*f.a*x-2*f.q*f.c*y)
  dsimp only [volume, energy]
  ring

theorem principal_two (f : Data K) (x y P Q : K) :
    principal3 (matrix f x y P Q) 2 =
      4*volume f*energy f*x*y*matrix f x y P Q 3 3 := by
  change (2*f.p*f.a*x-2*f.q*f.c*y)*(-2*f.t*f.d*x+2*f.v*f.r*f.b*y)*(-2*f.t*f.d*P-2*f.v*f.r*f.a*Q)
      -(2*f.p*f.a*x-2*f.q*f.c*y)*(f.v*f.r*y)*(-4*f.v*f.r*f.s*f.scale*Q)
      -(2*f.p*f.d*x+2*f.q*f.r*f.b*y)*(-2*f.t*f.a*x-2*f.v*f.c*y)*(-2*f.t*f.d*P-2*f.v*f.r*f.a*Q)
      +(2*f.p*f.d*x+2*f.q*f.r*f.b*y)*(f.v*f.r*y)*(4*f.t*f.s*f.scale*P)
      +(f.q*f.r*y)*(-2*f.t*f.a*x-2*f.v*f.c*y)*(-4*f.v*f.r*f.s*f.scale*Q)
      -(f.q*f.r*y)*(-2*f.t*f.d*x+2*f.v*f.r*f.b*y)*(4*f.t*f.s*f.scale*P) =
      4*volume f*energy f*x*y*(-2*f.t*f.d*P-2*f.v*f.r*f.a*Q)
  dsimp only [volume, energy]
  ring

theorem principal_three (f : Data K) (x y P Q : K) :
    principal3 (matrix f x y P Q) 3 =
      4*volume f*energy f*x*y*matrix f x y P Q 2 2 := by
  change (2*f.p*f.a*x-2*f.q*f.c*y)*(-2*f.t*f.d*x+2*f.v*f.r*f.b*y)*(-2*f.p*f.b*P-2*f.q*f.c*Q)
      -(2*f.p*f.a*x-2*f.q*f.c*y)*(f.t*x)*(4*f.q*f.r*f.s*f.scale*Q)
      -(2*f.p*f.d*x+2*f.q*f.r*f.b*y)*(-2*f.t*f.a*x-2*f.v*f.c*y)*(-2*f.p*f.b*P-2*f.q*f.c*Q)
      +(2*f.p*f.d*x+2*f.q*f.r*f.b*y)*(f.t*x)*(4*f.p*f.s*f.scale*P)
      +(-f.p*x)*(-2*f.t*f.a*x-2*f.v*f.c*y)*(4*f.q*f.r*f.s*f.scale*Q)
      -(-f.p*x)*(-2*f.t*f.d*x+2*f.v*f.r*f.b*y)*(4*f.p*f.s*f.scale*P) =
      4*volume f*energy f*x*y*(-2*f.p*f.b*P-2*f.q*f.c*Q)
  dsimp only [volume, energy]
  ring

theorem pair_zero_one (f : Data K) (x y P Q : K) :
    principal2 (matrix f x y P Q) 0 1 =
      4*volume f*(energy f+f.r*f.s*f.scale)*x*y := by
  change (2*f.p*f.a*x-2*f.q*f.c*y)*(-2*f.t*f.d*x+2*f.v*f.r*f.b*y)-(2*f.p*f.d*x+2*f.q*f.r*f.b*y)*(-2*f.t*f.a*x-2*f.v*f.c*y) =
      4*volume f*(energy f+f.r*f.s*f.scale)*x*y
  dsimp only [volume, energy]
  ring

theorem pair_two_three (f : Data K) (x y P Q : K) :
    principal2 (matrix f x y P Q) 2 3 =
      4*volume f*(energy f+f.r*f.s*f.scale)*P*Q := by
  change (-2*f.p*f.b*P-2*f.q*f.c*Q)*(-2*f.t*f.d*P-2*f.v*f.r*f.a*Q)-(-2*f.p*f.d*P+2*f.q*f.r*f.a*Q)*(-2*f.t*f.b*P+2*f.v*f.c*Q) =
      4*volume f*(energy f+f.r*f.s*f.scale)*P*Q
  dsimp only [volume, energy]
  ring

end Brent.Paper2.Nonlinear.EvenPencilFrame
