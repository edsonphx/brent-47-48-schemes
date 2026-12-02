import Brent.Paper2.Nonlinear.PencilCoefficientData
import Brent.Paper2.Nonlinear.SkewProduct

/-! The original alternating forms and receiving coefficients, shared
without importing the later mixed-Gram and trace proofs. -/
namespace Brent.Paper2.Nonlinear.SourceAlternating
open PhysicalSource
variable {K : Type*} [Field K] [CharZero K]

def entries (M : M4 (K:=K)) : Fin 6 → K :=
  ![M 0 1,M 0 2,M 0 3,M 1 2,M 1 3,M 2 3]

def rr (b : Base K) : M4 (K := K) :=
  SkewProduct.skew ![0,b.s*(b.r+1)*(b.w+b.z)*G b,
    -b.r*(b.s-1)*b.w*G b,b.r*(b.s-1)*(b.w+b.z),b.r*(b.r+1)*b.w,0]

def p0 (b : Base K) : M4 (K := K) := b.A • SourceEvenDet.recvP b 1

def p1 (b : Base K) : M4 (K := K) := -SourceEvenDet.recvP b 0

def tiny (b : Base K) : M4 (K := K) :=
  SkewProduct.skew ![-4*(b.A+1)*k b*b.s*b.r,
    2*b.s*(b.T*b.r+1),-2*b.r*(b.A*b.s+b.T),
    -2*b.r*(b.A+b.T*b.s),-2*b.A*b.r*(b.T+b.r),b.r]

end Brent.Paper2.Nonlinear.SourceAlternating
