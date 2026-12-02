import Brent.Paper2.Nonlinear.PhysicalSource

/-! The original numerator and denominator of the physical graph scalar. -/
namespace Brent.Paper2.Nonlinear.SourceAlternating
open PhysicalSource
variable {K : Type*} [Field K] [CharZero K]

def cgNum (b : Base K) : K :=
  (b.A-b.T)^2*(b.w+b.z)^2*(b.z+2)-
    b.A*(b.T+1)^2*b.w^2*(b.z+2)-4*b.A*b.T*b.z
def cgDen (b : Base K) : K := b.w*(b.A-b.T)*(b.T+1)*(b.w+b.z)*(b.z+2)

end Brent.Paper2.Nonlinear.SourceAlternating
