import Brent.Paper2.CoreData.Section
import Brent.Paper2.Nonlinear.PhysicalSource
import Brent.Paper2.Residual.InverseReplay
import Mathlib.Tactic

/-! The three combined full parity frames from the original
C151 bidirectional-data.json, with their rational functions
factorized. In the first mode the two four-dimensional support
frames are combined with the original global frame. In modes
one and two the paired parity frames are combined with the
original global frames. The convention is original = F * parity. -/
namespace Brent.Paper2.Nonlinear.OriginalFrames
open scoped BigOperators
variable {K : Type*} [Field K]

structure Moduli (K : Type*) where
  a : K
  b : K
  c : K
  r : K
  q : K

abbrev M := Matrix (Fin 8) (Fin 8) K

def d (v : Moduli K) : K := v.a-2*v.b
def e (v : Moduli K) : K := v.a*v.r^2-v.a+2*v.b
def n (v : Moduli K) : K := -v.a*(d v)^2+(v.a-2)*v.q^2*v.r^4

def frame0 (v : Moduli K) : M (K := K) :=
  let a := v.a; let r := v.r; let q := v.q; let c := v.c
  let d := d v; let n := n v
  let x := 4*q*r^2*d/n
  let y := 4*d^2/n
  let z := n/(q*r^2*d)
  let w := 2*a*d/(q*r^2*(a-2))
  !![2,2,2,2,0,0,0,0;
     0,0,0,0,x,2,-x,2;
     y,-x,y,x,0,0,0,0;
     2/a,2/(a-2),2/a,2/(a-2),0,0,0,0;
     -x,a*y/(a-2),x,a*y/(a-2),0,0,0,0;
     0,0,0,0,2,z,2,-z;
     0,0,0,0,-w,z,w,-z;
     2,0,2,0,-2*c,0,-2*c,0]

def frame1 (v : Moduli K) : M (K := K) :=
  let a := v.a; let b := v.b; let r := v.r; let d := d v; let e := e v
  let x := 2*a*r/d
  let y := 2*b*r/d
  let z := 2*b/(a*r)
  let w := 4*a*r/e
  !![2,x,0,0,2,-x,0,0;
     2/r,2,0,0,-2/r,2,0,0;
     0,0,-y,y,0,0,y,-y;
     0,0,z,-y,0,0,-z,y;
     0,0,-2,2,0,0,-2,2;
     2/r,x,0,0,-2/r,-x,0,0;
     0,0,-e/(r*d),e/d,0,0,e/(r*d),e/d;
     w,w,0,0,-w,-w,0,0]

def frame2 (v : Moduli K) : M (K := K) :=
  let a := v.a; let b := v.b; let c := v.c; let r := v.r; let q := v.q
  let d := d v; let e := e v; let n := n v
  let x := -2*d^2*e/(r^2*n)
  let y := n^2/(c*q^2*r^4*(a-2)*d*e)
  let z := b*n/(a*c*q*r^3*d)
  let w := 2*d^2/(a*q*r^3*(a-2))
  let u := n/(2*d^2)
  let p := -n/(c*d*e)
  !![0,x,0,0,0,x,0,0;
     -(-d+q*r)*n/(2*q*r*d^2),-(-d^2+(a-2)*q*r^3)/(q*r^3*(a-2)),0,y,
     -(d+q*r)*n/(2*q*r*d^2),-(d^2+(a-2)*q*r^3)/(q*r^3*(a-2)),0,y;
     e/d,0,0,0,e/d,0,0,0;
     0,0,0,z,0,0,0,-z;
     0,w,2*d*(-d+q*r)/(c*q*r*e),d*(-a^2+(a-2)*q*r)*n/(a*c*q^2*r^4*(a-2)*e),
     0,-w,2*d*(d+q*r)/(c*q*r*e),-d*(a^2+(a-2)*q*r)*n/(a*c*q^2*r^4*(a-2)*e);
     -e/(2*d),q*r*d*e/(a*n),1/c,n/(2*a*c*q*r^3),
     -e/(2*d),-q*r*d*e/(a*n),1/c,-n/(2*a*c*q*r^3);
     u,1,2*d/(c*e),p,u,1,2*d/(c*e),p;
     u,1,2*a*r^2/(c*e),p,u,1,2*a*r^2/(c*e),p]

def frame (v : Moduli K) (m : Fin 3) : M (K := K) :=
  ![frame0 v,frame1 v,frame2 v] m

def mark : Moduli Rat := ⟨1,1,1,1,1⟩

theorem marked_d : d mark= -1 := by norm_num [d,mark]
theorem marked_e : e mark=2 := by norm_num [e,mark]
theorem marked_n : n mark= -2 := by norm_num [n,d,mark]

/-- Explicit candidate inverses of the three original rational frames.
Their products are checked below; no property of an inverse generator
is trusted, and the physical frame coefficients are unchanged. -/
def inverseMark (m : Fin 3) : Matrix (Fin 8) (Fin 8) Rat :=
  ![!![1/4,0,0,0,-1/4,0,0,0;
       0,0,-1/4,-1/4,0,0,0,0;
       0,0,0,1/4,1/4,0,0,0;
       1/4,0,1/4,0,0,0,0,0;
       0,0,0,0,0,1/4,-1/4,0;
       0,1/4,0,0,0,0,1/4,0;
       1/4,0,0,1/4,0,-1/4,1/4,-1/2;
       1/4,1/4,0,1/4,0,-1/2,1/4,-1/2],
    !![1/4,0,0,0,0,0,0,1/4;
       0,1/4,0,0,0,-1/4,0,0;
       0,0,1/4,1/4,-1/4,0,-1/4,0;
       0,0,0,1/4,0,0,-1/4,0;
       1/4,0,0,0,0,-1/4,0,0;
       0,1/4,0,0,0,0,0,-1/4;
       0,0,0,0,-1/4,0,-1/4,0;
       0,0,1/4,0,0,0,-1/4,0],
    !![-1/4,1/2,-1/4,1/4,0,1/2,3/4,1/4;
       1/4,0,1/4,1/4,0,1/2,1/4,-1/4;
       1/4,0,-1/4,-1/4,-1/2,-1,-3/4,1/4;
       1/4,0,1/4,1/4,0,0,-1/4,-1/4;
       1/4,-1/2,-1/4,-1/4,0,-1/2,-3/4,-1/4;
       1/4,0,-1/4,-1/4,0,-1/2,-1/4,1/4;
       -1/4,0,1/4,1/4,1/2,1,1/4,1/4;
       1/4,0,1/4,-1/4,0,0,-1/4,-1/4]] m

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem marked_inverse_entries : ∀ m : Fin 3, ∀ i j : Fin 8,
    (inverseMark m*frame mark m) i j=(1 : Matrix (Fin 8) (Fin 8) Rat) i j := by
  decide +kernel

theorem marked_unit (m : Fin 3) : (frame mark m).det≠0 := by
  intro hz
  have he := congrArg Matrix.det (Matrix.ext (marked_inverse_entries m))
  rw [Matrix.det_mul,hz,mul_zero,Matrix.det_one] at he
  exact zero_ne_one he

def groups : Fin 2 → Fin 8 → Fin 16 :=
  ![![3,12,14,15,1,7,8,11],![0,4,10,13,2,5,6,9]]

theorem group_partition : Function.Bijective (fun x : Fin 2 × Fin 8 => groups x.1 x.2) := by decide

/-- The same five independent moduli after the actual A,T,s,r
reparametrization of the original section. -/
def graphModuli (A T s r c : K) : Moduli K :=
  ⟨2*A/(A+1),A*(1+r*s)/(A+1),c,r,2*A*T*s/(r*(A+1))⟩

def sectionBase (v : Moduli K) : Fin 5 → K :=
  let s4 := (2*v.b-v.a)/(v.b*v.r^2)
  let s0 := (v.a*v.b*s4+v.q^2*(2-v.a)/(v.b*s4))/(v.a+v.b*s4)
  ![s0,v.a,v.b,v.c,s4]

def graphSectionBase (A T s r c : K) : Fin 5 → K :=
  ![2*s*(A+T^2)/((A+1)*(r+s)),2*A/(A+1),
    A*(1+r*s)/(A+1),c,2*s/(r*(1+r*s))]

theorem section_base_binding (A T s r c : K)
    (h2 : (2 : K)≠0) (hA : A≠0) (hA1 : A+1≠0)
    (hr : r≠0) (hs : s≠0) (hsr : r+s≠0) (hprod : 1+r*s≠0) :
    sectionBase (graphModuli A T s r c)=graphSectionBase A T s r c := by
  have hsr' : s+r≠0 := by simpa only [add_comm] using hsr
  have hrrs : r*s+r^2≠0 := by
    rw [show r*s+r^2=r*(r+s) by ring]
    exact mul_ne_zero hr hsr
  funext i
  fin_cases i <;> simp [sectionBase,graphModuli,graphSectionBase] <;>
    field_simp [h2,hA,hA1,hr,hs,hsr,hprod] <;> ring_nf
  all_goals field_simp [hrrs,hsr'] <;> ring

noncomputable def sectionFactor [CharZero K] (v : Moduli K) (s : Fin 16) (m : Brent.Mode) (i : Fin 8) : K :=
  let x : Core.FactorSlot := (s,m,i)
  let ev := MvPolynomial.eval₂Hom (algebraMap Rat K) (sectionBase v)
  ev (ActualCore.num x)/ev (ActualCore.den x)

end Brent.Paper2.Nonlinear.OriginalFrames
