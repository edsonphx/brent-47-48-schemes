import Brent.Paper2.Nonlinear.SourceTangentAtZero

/-! Compact polynomial coordinates of the nine-entry odd boundary wedge.
These definitions are independent of the outside-vector source proofs. -/
namespace Brent.Paper2.Nonlinear.Receiving.SourceTangentBoundaryWedge
open PhysicalSource EtaPolynomialFactorization
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def q0 (b : Base K) : K := k b*b.w*(b.z+2)+b.z*j6 b
def q1 (b : Base K) : K := (b.A+1)*b.w*(b.z+2)+b.z*j6 b
def q2 (b : Base K) : K := -b.T*(b.A+1)*b.w*(b.z+2)+b.z*j5 b
def q3 (b : Base K) : K := -k b*b.w*(b.z+2)+b.T*b.z*j5 b

def cross23 (b : Base K) : K :=
  b.A*q0 b+b.A*b.T*b.r*q1 b+b.T*b.s*q2 b+b.T*b.s*b.r*q3 b
def cross32 (b : Base K) : K :=
  b.T*q0 b+b.T*b.r*q1 b-b.T*b.s*q2 b-b.s*b.r*q3 b

def wedgeScale (b : Base K) : K := k b*b.r/(32*b.T^2*b.z*(b.z+1))

def wedgeValue (b : Base K) : M4 (K := K) :=
  wedgeScale b •
    !![0,0,0,0;
      0,2*b.T*b.z*b.s*b.r*(b.T-1)*(b.A+b.T)*(b.A+1)^2*(b.z+2),
      4*b.T*b.z*b.s*b.r*(b.A+b.T)*(b.A+1)^2*(b.T*j13 b+b.r*j12 b),
      -4*b.T*b.z*b.s*b.r*(b.T-1)*(b.A+1)*k b*(b.A*j6 b+b.T*b.s*j5 b);
      0,b.T*b.s*(b.z+2)*(b.w+b.z)*(b.T*b.r+1)*(b.A+1)*(b.A+b.T),
      2*b.T*b.s*b.r*(b.z+2)*(b.w+b.z)*(b.T-1)*(b.T+1)*(b.A+1)*(b.A+b.T),
      -2*b.T*b.s*k b*cross23 b;
      0,-b.w*(b.z+2)*(b.T-1)*(b.A+1)*(b.A*b.s+b.T)*b.r,
      -2*(b.A+1)*b.r*cross32 b,
      2*b.w*(b.z+2)*b.s*b.r*(b.T-1)*(b.A-b.T)*(b.A+b.T)*k b]

end Brent.Paper2.Nonlinear.Receiving.SourceTangentBoundaryWedge
