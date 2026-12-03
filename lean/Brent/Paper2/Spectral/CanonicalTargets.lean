import Brent.Paper2.Nonlinear.PhysicalSource
import Brent.Paper2.Nonlinear.SmallDetCore
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Canonical target pencils of the exact symbolic target audit.
The upper polynomial source and the coordinate pencil E are
combined before applying the original alternate-mode permutations. -/
namespace Brent.Paper2.Spectral.CanonicalTargets
open scoped BigOperators
open Nonlinear.PhysicalSource (Base Hpoly flip)
variable {K : Type*} [Field K]
abbrev M := Matrix (Fin 8) (Fin 8) K
abbrev M4 := Matrix (Fin 4) (Fin 4) K

def base (A T s r : K) : Base K := ⟨A,T,s,r,0,0⟩
def H (A T s r : K) (h : Fin 4) : M (K := K) :=
  fun i j => if (i.val/4+j.val/4)%2=h.val/2 then
    if i.val<4 then Hpoly (base A T s r) h (Fin.ofNat 4 i.val) (Fin.ofNat 4 j.val)
    else -Hpoly (flip (base A T s r)) h (Fin.ofNat 4 i.val) (Fin.ofNat 4 j.val)
  else 0
def E (p : Fin 2) (h : Fin 4) : M (K := K) :=
  fun i j => if i.val%4=2*p.val+h.val%2 ∧
    j.val=(i.val+4*(h.val/2))%8 then 1 else 0
def allSlices (A T s r : K) (p : Fin 2) (h : Fin 8) : M (K := K) :=
  if h.val<4 then H A T s r (Fin.ofNat 4 h.val)
  else E p (Fin.ofNat 4 h.val)
def colOrder : Fin 8 → Fin 8 := ![0,1,4,5,2,3,6,7]
def alternate (A T s r : K) (mode p : Fin 2) (h : Fin 8) : M (K := K) :=
  fun i j => if mode=0 then allSlices A T s r p (colOrder j) h i
    else allSlices A T s r p (colOrder j) i h
def target (A T s r : K) (g : Fin 5) (h : Fin 4) : M (K := K) :=
  if g=0 then if h=0 then H A T s r 0+H A T s r 1 else H A T s r h
  else
    let mode : Fin 2 := Fin.ofNat 2 ((g.val-1)/2)
    let p : Fin 2 := Fin.ofNat 2 (g.val-1)
    let j : Fin 8 := Fin.ofNat 8 (2*p.val)
    let Y := alternate A T s r mode p
    if h=0 then Y j-Y (Fin.ofNat 8 (j.val+1))
    else Y (Fin.ofNat 8 (j.val+(if h=1 then 1 else h.val+2)))
def gradeBlock (a : M (K:=K)) (g : Fin 2) : M4 (K := K) :=
  fun i j => a (Fin.ofNat 8 (4*g.val+i.val)) (Fin.ofNat 8 (4*g.val+j.val))

def adj4 (a : M4 (K:=K)) : M4 (K := K) :=
  fun i j => Nonlinear.SmallDet.det4 (fun r c =>
    if r=j then if c=i then 1 else 0 else a r c)

theorem adj4_eq (a : M4 (K:=K)) : adj4 a=a.adjugate := by
  ext i j
  rw [adj4,Nonlinear.SmallDet.det4_eq,Matrix.adjugate_apply]
  congr 1
  ext r c
  by_cases h : r=j <;> simp [Matrix.updateRow,h,Pi.single_apply,eq_comm]

def inverseBlock (a : M4 (K:=K)) : M4 (K := K) :=
  (Nonlinear.SmallDet.det4 a)⁻¹ • adj4 a
theorem inverseBlock_left (a : M4 (K:=K))
    (h : Nonlinear.SmallDet.det4 a≠0) :
    inverseBlock a*a=1 := by
  rw [Nonlinear.SmallDet.det4_eq] at h
  rw [inverseBlock,adj4_eq,Nonlinear.SmallDet.det4_eq,
    Matrix.smul_mul,Matrix.adjugate_mul,smul_smul,inv_mul_cancel₀ h,one_smul]

def evenInverse (a : M (K:=K)) : M (K := K) :=
  fun i j => if i.val/4=j.val/4 then
    inverseBlock (gradeBlock a (Fin.ofNat 2 (i.val/4))) (Fin.ofNat 4 i.val) (Fin.ofNat 4 j.val)
  else 0

def normalized (A T s r : K) (g : Fin 5) (h : Fin 3) : M (K := K) :=
  target A T s r g h.succ*evenInverse (target A T s r g 0)
def grading : M (K:=K) := Matrix.diagonal (fun i : Fin 8 => if i.val<4 then 1 else -1)

def denom (A T s r : K) (g : Fin 5) : K :=
  if g=0 then A*T+A-T^2+3*T
  else if g=1 then A*r*s-A*r+A*s-A+r*s-r+5*s-1
  else if g=2 then T*(-4*T*s+r*s-r+s-1)
  else if g=3 then A*T*r+A*T*s+A*r*s+A+T^2*r*s+T^2+T*r+T*s
  else A*T*r*s+A*T+A*r+A*s+T^2*r+T^2*s+T*r*s+T

/-- Explicit coefficients, columns bc,b²,a², rows I,a,c².
The common denominator is denom. -/
def relation (A T s r : K) (g : Fin 5) : Matrix (Fin 3) (Fin 3) K :=
  let d := denom A T s r g
  if g=0 then !![0,d,0;
    -(A+T)*(T-1),2*(A+T)*(T-1),4*T;
    (A+T)*(T-1),-(3*A*T-A+T^2+T),(A-T)*(T+1)]
  else if g=1 then !![0,d,0;
    (A+1)*(r-1)*(s+1),2*(-2*A^2*r+A*r*s-5*A*r+A*s-A+r*s-3*r+3*s-1),-4*s;
    (A+1)*(r-1)*(s+1),(A+1)*(-4*A*r+r*s-5*r+s-1),(A+1)*(r+1)*(s-1)]
  else if g=2 then !![0,d,0;
    T*(r-1)*(s+1),2*(-2*T^2*s+T*r*s-T*r+T*s-T+2*r),4*T^2*s;
    T*(r-1)*(s+1),T*r*s-T*r+T*s-T+4*r,T*(r+1)*(s-1)]
  else if g=3 then
    let n := -A*T*r-A*T*s+A*r*s+A+T^2*r*s+T^2-T*r-T*s
    !![0,d,0;n,2*d,0;n,d,d]
  else
    let n := A*T*r*s+A*T-A*r-A*s-T^2*r-T^2*s+T*r*s+T
    !![0,d,0;n,2*d,0;n,d,d]
def baseWord (A T s r : K) (g : Fin 5) (i : Fin 3) : M (K := K) :=
  let f := normalized A T s r g
  ![1,f 0,f 2*f 2] i
def extraWord (A T s r : K) (g : Fin 5) (i : Fin 3) : M (K := K) :=
  let f := normalized A T s r g
  ![f 1*f 2,f 1*f 1,f 0*f 0] i
def unitOpen (A T s r : K) (g : Fin 5) : Prop :=
  ∀ e : Fin 2, Nonlinear.SmallDet.det4 (gradeBlock (target A T s r g 0) e)≠0

end Brent.Paper2.Spectral.CanonicalTargets
