import Brent.Paper2.Nonlinear.EvenBoundaryDet
import Brent.Paper2.Spectral.CanonicalTargets
import Mathlib.Tactic.FieldSimp

/-! Denominator-cleared, row/column-reduced polynomials of the actual
physical donor. The three independent adjugate words are exact
polynomial identities in A,T,s,r,z,w. No modular zero test is used.

The physical matrices are recovered by a common left and right
diagonal gauge. The lower grade uses the sign of sourceDen_flip.
The corrected Eraw(3,3) is essential: without its additional
4*A*T*w*(z+2) numerator term, the odd--odd word is false. -/
namespace Brent.Paper2.Nonlinear.DonorPolynomial

open PhysicalSource
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]

def graphDen (b : Base K) : K :=
  G b*(b.w+b.z)*(b.z+2)*b.w*(b.z+1)
def denominator (b : Base K) : K := 8*sourceDen b*graphDen b
def rowScale (b : Base K) : Fin 4 → K :=
  ![b.w*(b.A+1)*k b*(b.w+b.z)*(b.z+2),
    b.w*k b*(b.w+b.z)*(b.z+2)*G b,
    b.w*G b,b.T*(b.w+b.z)*G b]
def colScale (b : Base K) : Fin 4 → K :=
  ![b.A,k b,b.A*k b,b.A+1]
def rowWeight (b : Base K) : Fin 4 → K :=
  ![G b*(b.z+1),b.z+1,(b.w+b.z)*(b.z+1)*(b.z+2),
    b.w*(b.z+1)*(b.z+2)]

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

def smallH (b : Base K) (h : Fin 4) : M4 (K := K) :=
  if h=0 then smallH0 b else if h=1 then smallH1 b else
    fun i j => (if j=2 then 1 else -1) *
      (if h=2 then smallH0 (flipT b) else smallH1 (flipT b)) i j

def graphPoly (b : Base K) (h : Fin 4) : Fin 4 → K :=
  let A := b.A; let T := b.T; let z := b.z; let w := b.w
  let u := (b.s+b.r)*(b.s*b.r+1)
  if h=0 then
    ![-A*w*(A-T)*u*(z+1)*f b,
      -A*w*(T+1)*u*(z+1),
      A*z*u*(z+1)*((T+1)^2*w*(z+2)-4*T),
      A*w*z*(A-T)*(T+1)*u*(z+1)*(z+2)]
  else if h=1 then
    ![(T+1)*u*(w+z)*(z+1)*W b,
      (A-T)*u*(w+z)*(z+1),
      -z*(A-T)*(T+1)*u*(w+z)*(z+1)*(z+2),
      -z*u*(z+1)*L b]
  else if h=2 then
    ![-A*w*(A+T)*u*f b,A*w*(T-1)*u,
      -A*z*u*((T-1)^2*w*(z+2)-4*T*(z+1)^2),
      -A*w*z*(A+T)*(T-1)*u*(z+2)]
  else
    ![-(T-1)*u*(w+z)*W b,(A+T)*u*(w+z),
      -z*(A+T)*(T-1)*u*(w+z)*(z+2),
      -z*u*(L b+4*A*T*w*(z+2))]

def P (b : Base K) (h : Fin 4) : M4 (K := K) :=
  fun i j => rowWeight b i*smallH b h i j-
    (if i=j then graphPoly b h i else 0)

theorem graphDen_ne (b : Base K) (u : UnitOpen b) :
    graphDen b≠0 := by
  simp [graphDen,u.G,u.wz,u.z2,u.w,u.z1]

theorem denominator_ne (b : Base K) (u : UnitOpen b) :
    denominator b≠0 := by
  simp [denominator,sourceDen_ne_zero b u,graphDen_ne b u]

theorem rowScale_ne (b : Base K) (u : UnitOpen b) (i : Fin 4) :
    rowScale b i≠0 := by
  fin_cases i <;> simp [rowScale,k,u.w,u.A1,u.k,u.wz,u.z2,u.G,u.T]

theorem colScale_ne (b : Base K) (u : UnitOpen b) (i : Fin 4) :
    colScale b i≠0 := by
  fin_cases i <;> simp [colScale,k,u.A,u.A1,u.k]

theorem rowScale_flip (b : Base K) : rowScale (flip b)=rowScale b := rfl
theorem colScale_flip (b : Base K) : colScale (flip b)=colScale b := rfl
theorem denominator_flip (b : Base K) :
    denominator (flip b)= -denominator b := by
  rw [denominator,sourceDen_flip]
  change 8*(-sourceDen b)*graphDen b= -(8*sourceDen b*graphDen b)
  ring

/-- Entrywise exact binding of the reduced polynomials to the original
donor slices, after a common scalar and row/column clearing. -/
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reduced_binding (b : Base K) (u : UnitOpen b) (h i j : Fin 4) :
    rowScale b i*P b h i j*colScale b j=
      denominator b*donor b h i j := by
  have hsd := sourceDen_ne_zero b u
  have hk : k b≠0 := u.k
  fin_cases h <;> fin_cases i <;> fin_cases j <;>
    simp [P,rowScale,colScale,rowWeight,smallH,smallH0,smallH1,graphPoly,
      denominator,graphDen,donor,diag,H,Hpoly,H0,H1,oddSign,columnSign,
      E,Eraw,flipT,Matrix.sub_apply,sourceDen,k] <;>
    field_simp [u.A,u.T,u.A1,u.k,u.sr,u.sr1,u.G,u.wz,u.z2,u.w,u.z1] <;>
    ring

open Spectral.CanonicalTargets (adj4 adj4_eq)

def next (b : Base K) (h : Fin 4) : Base K :=
  if h.val<2 then b else flip b

def word (b : Base K) (h k : Fin 4) : M4 (K := K) :=
  P b h*adj4 (P (next b h) 1)*P (next b h) k

/-- The two even reference determinant polynomials are identical.
The cleared identities below therefore use the same determinant,
rather than multiplying by an additional quartic in each chart. -/
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem det_equal (b : Base K) : (P b 1).det=(P (flip b) 1).det := by
  rw [← SmallDet.det4_eq,← SmallDet.det4_eq]
  simp [SmallDet.det4,SmallDet.det3,P,rowWeight,smallH,smallH1,
    graphPoly,flip,G,G0,k,W,L,Matrix.submatrix_apply,Fin.sum_univ_succ,
    Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

/-- Independent exact mixed-parity adjugate word (0,2). -/
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem word02 (b : Base K) : word b 0 2=word b 2 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [word,next,P,rowWeight,smallH,smallH0,smallH1,graphPoly,
      flip,flipT,G,G0,k,f,W,L,adj4,SmallDet.det4,SmallDet.det3,
      Matrix.mul_apply,Matrix.submatrix_apply,Fin.sum_univ_succ,
      Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

/-- Independent exact mixed-parity adjugate word (0,3). -/
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem word03 (b : Base K) : word b 0 3=word b 3 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [word,next,P,rowWeight,smallH,smallH0,smallH1,graphPoly,
      flip,flipT,G,G0,k,f,W,L,adj4,SmallDet.det4,SmallDet.det3,
      Matrix.mul_apply,Matrix.submatrix_apply,Fin.sum_univ_succ,
      Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

/-- Independent exact odd--odd adjugate word (2,3). -/
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem word23 (b : Base K) : word b 2 3=word b 3 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [word,next,P,rowWeight,smallH,smallH0,smallH1,graphPoly,
      flip,flipT,G,G0,k,f,W,L,adj4,SmallDet.det4,SmallDet.det3,
      Matrix.mul_apply,Matrix.submatrix_apply,Fin.sum_univ_succ,
      Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

theorem det_next (b : Base K) (h : Fin 4) :
    (P (next b h) 1).det=(P b 1).det := by
  unfold next
  split
  · rfl
  · exact (det_equal b).symm

theorem word_reference (b : Base K) (h : Fin 4) :
    word b 1 h=word b h 1 := by
  change P b 1*adj4 (P b 1)*P b h=
    P b h*adj4 (P (next b h) 1)*P (next b h) 1
  calc
    _ = (P b 1).det • P b h := by
      rw [adj4_eq,Matrix.mul_adjugate,Matrix.smul_mul,Matrix.one_mul]
    _ = _ := by
      rw [mul_assoc,adj4_eq,Matrix.adjugate_mul,Matrix.mul_smul,
        Matrix.mul_one,det_next]

theorem word_commutes (b : Base K) (h k : Fin 4) :
    word b h k=word b k h := by
  fin_cases h <;> fin_cases k <;>
    first
    | rfl
    | exact word_reference b _
    | exact (word_reference b _).symm
    | exact word02 b
    | exact (word02 b).symm
    | exact word03 b
    | exact (word03 b).symm
    | exact word23 b
    | exact (word23 b).symm

end Brent.Paper2.Nonlinear.DonorPolynomial
