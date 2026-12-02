import Brent.Paper2.Nonlinear.BoundaryCorrectionPolynomials
import Brent.Paper2.Nonlinear.EtaPolynomialData

/-! Original compact numerator formulas for the eta correction.
The archive decoding and physical correction binding are supplied by
`EtaDivisionData` and `DonorDivisionActualCoefficients`. -/
namespace Brent.Paper2.Nonlinear.Receiving.DonorDivisionPolynomial
open PhysicalSource DonorDivisionBoundary GraphReflection EtaDivisionData
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def etaNumer (p : Base K) : M2 (K := K) :=
  let A:=p.A; let T:=p.T; let s:=p.s; let r:=p.r; let z:=p.z; let w:=p.w
  let j5:=(A-T)*z-2*T; let j6:=(A-T)*z+2*A
  let j12:=(T+1)*z+2; let j13:=(T+1)*z+2*T
  let n0:=(T-1)*(T+1)*(w+z)*(z+2)*w*j5*j6
  let n1:= -j12*(w+z)*(z+2)*j13*w*(A-T)*(A+T)
  let an:=A*(r*n0+s*n1-s*r^2*n1-s^2*r*n0)
  let bn:= -A*(r*(T+1)*j5*f10P p+s*j12*(A-T)*f16P p+
      s*r^2*j13*(A-T)*f17P p+s^2*r*(T+1)*j6*f18P p)
  let cn:=r*(T+1)*(z+2)*(w+z)^2*j5*j6^2+
      s*j12*(z+2)*(w+z)^2*(A-T)*j5*j6+
      s*r^2*(z+2)*j13*(w+z)^2*(A-T)*j5*j6+
      s^2*r*(T+1)*(z+2)*(w+z)^2*j6*j5^2
  !![an,bn;cn,-an]

def cNumer (p : Base K) : M2 (K := K) :=
  !![0,p.A^2*xN p*(p.z+1)^2;-p.A*xN p*(p.z+1)^2,0]

end Brent.Paper2.Nonlinear.Receiving.DonorDivisionPolynomial

namespace Brent.Paper2.Nonlinear.Receiving.DonorDivisionActualCoefficients
open PhysicalSource DonorDivisionBoundary GraphReflection EtaDivisionData
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def eScale (p : Base K) : K :=
  GraphReflection.F p/(p.A*(p.z+1)*lvN p*etaDen p)

end Brent.Paper2.Nonlinear.Receiving.DonorDivisionActualCoefficients
