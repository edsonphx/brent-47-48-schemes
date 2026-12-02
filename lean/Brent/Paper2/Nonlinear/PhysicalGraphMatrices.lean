import Brent.Paper2.Nonlinear.GraphReflectionPolynomials
import Brent.Paper2.GraphMatrixCoordinates

/-! Original physical graph matrices before their gauge certificates. -/
namespace Brent.Paper2.Nonlinear.Receiving.GraphReflection
open PhysicalSource
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def graphC (p : Base K) : K :=
  -p.w*(p.A+1)*k p*(p.w+p.z)*(p.z+2)/(p.z*G p)
def physicalY (p : Base K) : M2 (K := K) :=
  !![(p.A-p.T)*(p.z*graphC p+p.w)/(2*p.T),
      -(p.T+1)*k p*p.w/(2*p.T*(p.A+1));
      (p.T+1)*(p.z*graphC p+p.w+p.z)/(2*p.T),
      (p.A-p.T)*k p*(p.w+p.z)/(2*p.A*p.T*(p.A+1))]
def had (p : Base K) (M : M2 (K := K)) : M2 (K := K) :=
  fun i j => M i j*MarkedGraph.had p.A p.T i j

end Brent.Paper2.Nonlinear.Receiving.GraphReflection
