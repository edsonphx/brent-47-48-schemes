import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Field.Defs

/-! Compact exact factorization of the four polynomials
polynomial_T0 from source160.json and the sixteen entries of
odd-graph-factors.json in variables A,T,s,r,z,w. The odd source
blocks follow from the even blocks by T -> -T and the indicated
row/column signs. These are the original source formulas, not
values inferred from the modular coefficient witnesses. -/
namespace Brent.Paper2.Nonlinear.PhysicalSource

structure Base (K : Type*) where
  A : K
  T : K
  s : K
  r : K
  z : K
  w : K

variable {K : Type*} [Field K]
abbrev M4 := Matrix (Fin 4) (Fin 4) K
abbrev M8 := Matrix (Fin 8) (Fin 8) K

def flip (b : Base K) : Base K := {b with s := -b.s, r := -b.r}
def flipT (b : Base K) : Base K := {b with T := -b.T}
def k (b : Base K) : K := b.A+b.T^2
def sourceDen (b : Base K) : K :=
  b.A*b.T*(b.A+1)*k b*(b.s+b.r)*(b.s*b.r+1)

/-- Original un-conjugated upper polynomial blocks, including
their exact rational coefficients. -/
def H0 (b : Base K) : M4 (K := K) :=
  let A := b.A; let T := b.T; let s := b.s; let r := b.r
  let k := A+T^2
  !![A*r*(A+1)*k*(s-1)*(A*s+T)/4,
     A*r*(A+1)*k^2*(T+r)*(s-1)/4,
     -A*r*(A+1)*k^2*(s-1)/8,0;
     -A*s*k*(r+1)*(A*s+T)/4,
     -A*s*k^2*(T+r)*(r+1)/4,A*s*k^2*(r+1)/8,0;
     A*r*s*(A+1)*(A-T)*k*(s-1)/2,
     A*r*s*(A+1)*k^2*(T+1)*(r+1)/2,
     -A*k*(A^2*r*s-A^2*r+A*T^2*r^2*s+A*T^2*r*s+
       A*T*r^2*s+A*T*r*s^2+A*T*r+A*T*s+A*r*s+A*s-T^2*r*s^2+T^2*r*s)/4,
     A*r*(A+1)*(A*T*r*s+A*T+A*r+A*s+T^2*r+T^2*s+T*r*s+T)/4;
     A*T*s^2*(A+1)*(A-T)*k*(r+1)/2,
     -A*T*r*s*(A+1)*k^2*(T+1)*(s-1)/2,
     A*T*s*k*(-A^2*r-A^2+A*T^2*r*s-A*T^2*r+A*s-A+T^2*r*s+T^2*s)/4,
     -A*T*(A+1)*(A*T*r*s^2+A*T*s+A*r^2*s+A*r*s^2-T^2*r-T^2*s-T*r^2*s-T*r)/4]

def H1 (b : Base K) : M4 (K := K) :=
  let A := b.A; let T := b.T; let s := b.s; let r := b.r
  let k := A+T^2
  !![-A*s*(A+1)*k*(r+1)*(T*r+1)/4,
     r*(A+1)*k^2*(A+T*s)*(r+1)/4,0,r*(A+1)^2*k*(r+1)/8;
     -A*s*k*(s-1)*(T*r+1)/4,r*k^2*(A+T*s)*(s-1)/4,0,r*(A+1)*k*(s-1)/8;
     A*r*s*(A+1)*k*(T+1)*(s-1)/2,
     -r*s*(A+1)*(A-T)*k^2*(r+1)/2,
     A*k*(A*T*r^2*s+A*T*r+A*r+A*s-T^2*r^2*s-T^2*r*s^2-T*r*s^2-T*s)/4,
     -r*(A+1)*(A^2*r*s+A^2*s+A*T^2*s-A*T^2+A*r*s-A*r-T^2*r-T^2)/4;
     A*T*s^2*(A+1)*k*(T+1)*(r+1)/2,
     T*r*s*(A+1)*(A-T)*k^2*(s-1)/2,
     -A*T*s*k*(A*T*r*s+A*T+A*r+A*s+T^2*r+T^2*s+T*r*s+T)/4,
     -T*(A+1)*(-A^2*r*s^2+A^2*r*s+A*T^2*r*s+A*T^2*s+A*T*r^2*s+
       A*T*r*s^2+A*T*r+A*T*s+A*r^2*s+A*r*s+T^2*r*s-T^2*r)/4]

def oddSign (i j : Fin 4) : K :=
  (if i.val<3 then -1 else 1)*(if j=3 then -1 else 1)
def columnSign (j : Fin 4) : K := if j.val<2 then 1 else -1

def Hpoly (b : Base K) (h : Fin 4) : M4 (K := K) :=
  if h=0 then H0 b else if h=1 then H1 b else
  fun i j => oddSign i j*columnSign j*
    (if h=2 then H0 (flipT b) else H1 (flipT b)) i j

def H (b : Base K) (h : Fin 4) : M4 (K := K) :=
  fun i j => Hpoly b h i j/sourceDen b

def G0 (b : Base K) : K := (b.A-b.T)^2*b.z*(b.z+2)-4*b.A*b.T
def G (b : Base K) : K := G0 b+(b.A+1)*k b*b.w*(b.z+2)
def f (b : Base K) : K := ((b.T+1)*b.z+2*b.T)*((b.T+1)*b.z+2)
def W (b : Base K) : K :=
  ((b.A-b.T)*b.z+2*b.A)*((b.A-b.T)*b.z-2*b.T)
def L (b : Base K) : K := (b.A-b.T)^2*(b.w+b.z)*(b.z+2)-4*b.A*b.T

/-- Graph entries before the prescribed odd column signs. -/
def Eraw (b : Base K) : Matrix (Fin 4) (Fin 4) K :=
  let A := b.A; let T := b.T; let z := b.z; let w := b.w; let k := A+T^2
  !![-A*w*(A-T)*f b/(8*T*G b),
     -w*k*(T+1)/(8*T*(A+1)),
     A*z*((T+1)^2*w*(z+2)-4*T)/(8*T*(A+1)*(w+z)*(z+2)),
     z*(A-T)*(T+1)/(8*k);
     (T+1)*(w+z)*W b/(8*T*G b),
     (A-T)*k*(w+z)/(8*A*T*(A+1)),
     -z*(A-T)*(T+1)/(8*T*(A+1)),
     -z*L b/(8*A*w*k*(z+2));
     -A*w*(A+T)*f b/(8*T*(z+1)*G b),
     w*k*(T-1)/(8*T*(A+1)*(z+1)),
     A*z*((T-1)^2*w*(z+2)-4*T*(z+1)^2)/(8*T*(A+1)*(w+z)*(z+1)*(z+2)),
     z*(A+T)*(T-1)/(8*k*(z+1));
     -(T-1)*(w+z)*W b/(8*T*(z+1)*G b),
     (A+T)*k*(w+z)/(8*A*T*(A+1)*(z+1)),
     z*(A+T)*(T-1)/(8*T*(A+1)*(z+1)),
     z*(L b+4*A*T*w*(z+2))/(8*A*w*k*(z+1)*(z+2))]

def pair (h : Fin 4) : Fin 4 := ![1,0,3,2] h
def reflectScale (b : Base K) (j : Fin 4) : K :=
  ![-(b.A+1)/k b,k b/(b.A*(b.A+1)),k b/(b.T*(b.A+1)),
      -b.T*(b.A+1)/(b.A*k b)] j

def E (b : Base K) (h j : Fin 4) : K :=
  Eraw b h j*(if h.val<2 then 1 else columnSign j)

def Eprime (b : Base K) (h j : Fin 4) : K :=
  ((b.z+2)/b.z)*reflectScale b j*
    (if h.val%2=0 then -b.A*Eraw b (pair h) (pair j)
      else Eraw b (pair h) (pair j))*
    (if h.val<2 then 1 else -1)

def diag (f : Fin 4 → K) : M4 (K := K) := fun i j => if i=j then f i else 0

def donor (b : Base K) (h : Fin 4) : M4 (K := K) := H b h-diag (E b h)
def receiver (b : Base K) (h : Fin 4) : M4 (K := K) :=
  (if h.val%2=0 then 1 else -b.A⁻¹) • (H b (pair h)-diag (Eprime b (pair h)))

def omega (b : Base K) : M4 (K := K) :=
  let A := b.A; let T := b.T; let s := b.s; let r := b.r
  !![0,0,s*T*(r+1),-r*(s-1);
     0,0,(A+1)*r*T*(s-1),(A+1)*r*(r+1);
     -s*T*(r+1),-(A+1)*r*T*(s-1),0,0;
     r*(s-1),-(A+1)*r*(r+1),0,0]

def graded (b : Base K) (h : Fin 4) (B : Base K → Fin 4 → M4 (K := K)) : M8 (K := K) :=
  fun i j => if (i.val/4+j.val/4)%2=h.val/2 then
    B (if i.val<4 then b else flip b) h (Fin.ofNat 4 i.val) (Fin.ofNat 4 j.val)
  else 0

def R (b : Base K) (h : Fin 4) : M8 (K := K) := graded b h receiver
def D (b : Base K) (h : Fin 4) : M8 (K := K) := graded b h donor
def Om (b : Base K) : M8 (K := K) := graded b 0 (fun x _ => omega x)

def cg (b : Base K) : K :=
  ((b.A-b.T)^2*(b.w+b.z)^2*(b.z+2)-
    b.A*(b.T+1)^2*b.w^2*(b.z+2)-4*b.A*b.T*b.z)/
  (b.w*(b.A-b.T)*(b.T+1)*(b.w+b.z)*(b.z+2))

end Brent.Paper2.Nonlinear.PhysicalSource
