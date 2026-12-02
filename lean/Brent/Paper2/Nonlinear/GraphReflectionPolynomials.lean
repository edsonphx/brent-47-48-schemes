import Brent.Paper2.Nonlinear.PhysicalSource
import Brent.Paper2.Nonlinear.MatrixTwoByTwo

/-! The original denominator-cleared physical graph matrices and scalar invariants. -/
namespace Brent.Paper2.Nonlinear.Receiving.GraphReflection
open PhysicalSource
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def denB (p : Base K) : K := (p.A+p.T)^2*p.w*(p.w+p.z)
def BN (p : Base K) : M2 (K := K) :=
  !![-PhysicalSource.L p*(p.w+p.z),
      -p.A*(p.A-p.T)*(p.T+1)*(p.z+2)*p.w*(p.w+p.z);
      -(p.A-p.T)*(p.T+1)*(p.z+2)*p.w*(p.w+p.z),
      -p.A*((p.T+1)^2*p.w*(p.z+2)-4*p.T)*p.w]
def ON (p : Base K) : M2 (K := K) :=
  !![-(PhysicalSource.L p+4*p.A*p.T*p.w*(p.z+2))*(p.w+p.z),
      p.A*(p.T-1)*(p.z+2)*(p.A+p.T)*p.w*(p.w+p.z);
      (p.T-1)*(p.z+2)*(p.A+p.T)*p.w*(p.w+p.z),
      -p.A*((p.T-1)^2*p.w*(p.z+2)-4*p.T*(p.z+1)^2)*p.w]
def hn (p : Base K) : K := tr (BN p)
def dn (p : Base K) : K := det (BN p)
def F (p : Base K) : K := 4*dn p*(p.z+1)^2-hn p*hn p*p.z*(p.z+2)
def VN (p : Base K) : M2 (K := K) :=
  (F p-2*dn p*(p.z+1)*(p.z+2)) • (1 : M2)+
    (hn p*p.z*(p.z+2)) • BN p
def NN (p : Base K) : M2 (K := K) :=
  ((p.z+1)*(F p-2*dn p*(p.z+1)*(p.z+2)+hn p*hn p*p.z*(p.z+2))) • (1 : M2)-
    (hn p*p.z*(p.z+2)) • ON p
def lvN (p : Base K) : K :=
  (p.z+1)*(F p-4*dn p*(p.z+1)*(p.z+2))+p.z^2*hn p*hn p*(p.z+2)

end Brent.Paper2.Nonlinear.Receiving.GraphReflection
