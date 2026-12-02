import Brent.Paper2.Nonlinear.EtaDivisionData
import Brent.Paper2.Nonlinear.SourceAffineBinding

/-! Three reduced polynomial words for the weighted donor division.
The quotient formulas are checked against the actual source in
independent entries. They are not rational inverses or sample fits. -/
namespace Brent.Paper2.Nonlinear.Receiving.DonorDivisionWords
open PhysicalSource SourceAlternating
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]

def JRed (p : Base K) : M4 (K:=K) :=
  let A:=p.A; let T:=p.T; let s:=p.s; let r:=p.r; let z:=p.z; let w:=p.w
  let j5:=(A-T)*z-2*T; let j6:=(A-T)*z+2*A
  let j12:=(T+1)*z+2; let j13:=(T+1)*z+2*T
  let jU:=PhysicalSource.L p+2*A*(T+1)*w
  let jV:=PhysicalSource.L p+2*A*T*(T+1)*w
  let jC:=z*PhysicalSource.L p-2*A*T*(T+1)*w*(z+2)
  let jD:=z*PhysicalSource.L p-2*A*(T+1)*w*(z+2)
  let jB:=(A-T)*(w+z); let jE:=jB*(z+2)
  !![0,(1+T)*r*(z+w)*j5*j6,
    2*r*A*(T*j12*jU+j13*jV*r),
    -2*(1+T)*r*(z+w)*(A+T*s)*j5*j6;
    -r*(z+w)*(A-T),0,
    -2*r*(T*(jB+2*A)+A*(jB-2*T)*s),
    -2*s*(1+T*r)*(z+w)*(A-T);
    2*r*(T*j12+j13*r)*(z+w)*(z+2)*A*(A-T),
    -2*(1+T)*r*(z+w)*(z+2)*(T*j6+A*j5*s),0,
    4*(1+T)*s*r*z*(z+w)*(z+2)*(A-T)*(1+A)*k p;
    -2*r*(A*j5*(jE+2*T*z)+T*(jE-2*A*z)*j6*s),
    -2*s*(jC+T*jD*r),-4*s*r*z*(1+A)*k p*PhysicalSource.L p,0]

def L0Red (p : Base K) : M4 (K:=K) :=
  let A:=p.A; let T:=p.T; let s:=p.s; let r:=p.r; let z:=p.z; let w:=p.w
  let j5:=(A-T)*z-2*T; let j6:=(A-T)*z+2*A
  let j12:=(T+1)*z+2; let j13:=(T+1)*z+2*T
  let v0:= -2*z*w-z^2*w-4*T*w-6*T*z*w-2*T*z^2-2*T*z^2*w-
    2*T^2*z*w-T^2*z^2*w+4*A*w+4*A*z+2*A*z*w+2*A*z^2
  let v1:= -4*T^2*w-4*T^2*z-2*T^2*z*w-2*T^2*z^2+2*A*z*w+A*z^2*w+
    4*A*T*w+6*A*T*z*w+2*A*T*z^2+2*A*T*z^2*w+2*A*T^2*z*w+A*T^2*z^2*w
  let v2:= -2*T^2*w-2*T^2*z-2*A*w-A*z*w+4*A*T-2*A*T*w+2*A*T*z-
    2*A*T*z*w-2*A*T^2*w-A*T^2*z*w
  let v3:= 2*w+z*w-4*T+2*T*w-2*T*z+2*T*z*w+2*T^2*w+T^2*z*w+2*A*w+2*A*z
  !![0,-4*(1+T)*s*r*z*(z+w)*(z+2)*(1+A)*k p*G p,
    -s*((2*w+2*z+z*w+2*T*w+T*z*w)+(2*w+z*w+2*T*w+2*T*z+T*z*w)*r)*G p,
    (1+T)*(s-1)*r*(z+w)*(z+2)*G p;
    4*s*r*z*(z+w)*(z+2)*(A-T)*(1+A)*k p,0,
    r*(A*j5*v0+j6*v1*s),
    r*(1+r)*j12*(z+w)*(z+2)*j13*A*(A-T);
    s*z*(j13+j12*r)*(z+w)*(z+2)*(A-T),
    (1+T)*r*z*(z+w)*(z+2)*(2*T+T*z-A*z+j6*s)*G p,0,0;
    r*z*(z+2)*(v2+A*v3*s),
    -r*z*(z+2)*(j12*(w-2*T+T*w)+j13*(-2+w+T*w)*r)*A*G p,
    r*z*G p,0]

def L1Red (p : Base K) : M4 (K:=K) :=
  let A:=p.A; let T:=p.T; let s:=p.s; let r:=p.r; let z:=p.z; let w:=p.w
  let j5:=(A-T)*z-2*T; let j6:=(A-T)*z+2*A
  let j12:=(T+1)*z+2; let j13:=(T+1)*z+2*T
  let jU:=PhysicalSource.L p+2*A*(T+1)*w
  let jV:=PhysicalSource.L p+2*A*T*(T+1)*w
  let jC:=z*PhysicalSource.L p-2*A*T*(T+1)*w*(z+2)
  let jD:=z*PhysicalSource.L p-2*A*(T+1)*w*(z+2)
  let jB:=(A-T)*(w+z); let jE:=jB*(z+2)
  !![0,4*s*r*z*(z+2)*w*(A-T)*(1+A)*k p*G p,
    s*(1+r)*(z+2)*w*(A-T)*G p,
    -r*((2*T*w+T*z*w+T*z^2-2*A*w-2*A*z-A*z*w-A*z^2)+(jE-2*A*z)*s)*G p;
    4*(1+T)*s*r*z*(z+2)*w*A*(1+A)*k p,0,
    -(1+T)*(s-1)*r*(z+2)*w*A*j5*j6,
    -r*A*(j12*jC+j13*jD*r);
    -s*z*(z+2)*(jU+jV*r),
    -r*z*(z+2)*G p*(-j5*(jB+2*A)+(jB-2*T)*j6*s),0,-r*z*G p;
    -(1+T)*r*z*(z+2)*w*A*(T*z-2*A-A*z+j5*s),
    r*z*(z+2)*(j12+j13*r)*w*A*(A-T)*G p,0,0]

def srUnit (p : Base K) : K := (p.s+p.r)*(p.s*p.r+1)
def tinyAdj (p : Base K) : M4 (K:=K) :=
  PfaffianAdjugate.adj (entries (tiny p))

theorem tiny_entries (p : Base K) :
    SkewProduct.skew (entries (tiny p))=tiny p := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem tiny_inverse_numerator (p : Base K) :
    tinyAdj p*tiny p=pf (tiny p) • (1 : M4) := by
  have h := PfaffianAdjugate.right (entries (tiny p))
  simpa only [tiny_entries,tinyAdj,pf] using h

theorem tiny_inverse_numerator_right (p : Base K) :
    tiny p*tinyAdj p=pf (tiny p) • (1 : M4) := by
  have h := PfaffianAdjugate.left (entries (tiny p))
  simpa only [tiny_entries,tinyAdj,pf] using h

theorem tiny_pf_factor (p : Base K) :
    pf (tiny p)=4*p.A*p.T*p.r*srUnit p := by
  simp [pf,entries,tiny,SkewProduct.skew,SkewProduct.pf,srUnit,k] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem J_binding_entry (p : Base K) (i j : Fin 4) :
    (DonorPolynomial.P p 1*tinyAdj p) i j=
      srUnit p*(p.z+1)*JRed p i j := by
  fin_cases i <;> fin_cases j <;>
    simp [JRed,srUnit,tinyAdj,entries,tiny,PfaffianAdjugate.adj,
      PfaffianAdjugate.star,SkewProduct.skew,DonorPolynomial.P,
      DonorPolynomial.rowWeight,DonorPolynomial.smallH,DonorPolynomial.smallH1,
      DonorPolynomial.graphPoly,G,G0,k,W,PhysicalSource.L,
      Matrix.mul_apply,Fin.sum_univ_succ] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem L0_binding_entry (p : Base K) (i j : Fin 4) :
    ((p0 p).transpose*rd p) i j=srUnit p*p.A*p.w*L0Red p i j := by
  fin_cases i <;> fin_cases j <;>
    simp [L0Red,p0,rd,srUnit,SourceEvenDet.recvP,SourceEvenDet.recvGraph,
      SourceEvenDet.recvWeight,DonorPolynomial.smallH,DonorPolynomial.smallH1,
      G,G0,k,f,W,PhysicalSource.L,Matrix.mul_apply,Matrix.transpose_apply,
      Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_succ] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem L1_binding_entry (p : Base K) (i j : Fin 4) :
    ((p1 p).transpose*rd p) i j=srUnit p*(p.w+p.z)*L1Red p i j := by
  fin_cases i <;> fin_cases j <;>
    simp [L1Red,p1,rd,srUnit,SourceEvenDet.recvP,SourceEvenDet.recvGraph,
      SourceEvenDet.recvWeight,DonorPolynomial.smallH,DonorPolynomial.smallH0,
      G,G0,k,f,W,PhysicalSource.L,Matrix.mul_apply,Matrix.transpose_apply,
      Matrix.neg_apply,Fin.sum_univ_succ] <;> ring

theorem J_binding (p : Base K) :
    DonorPolynomial.P p 1*tinyAdj p=(srUnit p*(p.z+1)) • JRed p := by
  ext i j
  exact J_binding_entry p i j
theorem L0_binding (p : Base K) :
    (p0 p).transpose*rd p=(srUnit p*p.A*p.w) • L0Red p := by
  ext i j
  exact L0_binding_entry p i j
theorem L1_binding (p : Base K) :
    (p1 p).transpose*rd p=(srUnit p*(p.w+p.z)) • L1Red p := by
  ext i j
  exact L1_binding_entry p i j

end Brent.Paper2.Nonlinear.Receiving.DonorDivisionWords
