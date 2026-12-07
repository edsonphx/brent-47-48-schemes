import Brent.Paper2.Nonlinear.PencilCoefficientData
import Brent.Paper2.Nonlinear.DonorPolynomialData

/-! Original reduced receiving pencil coefficients and clearing factors. -/
namespace Brent.Paper2.Nonlinear.SourceEvenDet
open PhysicalSource
variable {K : Type*} [Field K] [CharZero K]

def recvDen (b : Base K) : K :=
  DonorPolynomial.denominator b*b.z*b.A*b.T*(b.A+1)*k b

def recvRow (b : Base K) : Fin 4 → K :=
  let A:=b.A; let T:=b.T; let z:=b.z; let w:=b.w
  ![T*(z+1)*(w+z)*(z+2)*w*A*(A+1)^2*k b^2*G b,
    T*(z+1)*(w+z)*(z+2)*w*A*(A+1)*k b^2,
    T*z*(z+1)*(w+z)*(z+2)*A*(A+1)*k b*G b,
    z*(z+1)*(z+2)*w*T^2*A*(A+1)*k b*G b]

def recvRaw (b : Base K) (h : Fin 2) : M4 (K := K) :=
  H b (Fin.castLE (by decide) h)-diag (Eprime b (Fin.castLE (by decide) h))

end Brent.Paper2.Nonlinear.SourceEvenDet
