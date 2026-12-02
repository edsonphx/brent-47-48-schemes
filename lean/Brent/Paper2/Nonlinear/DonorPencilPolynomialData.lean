import Brent.Paper2.Nonlinear.PencilCoefficientData

/-! The unchanged polynomial coefficients and diagonal weights of the original donor.
They are shared independently of parity, determinant and inverse proofs. -/
namespace Brent.Paper2.Nonlinear.DonorPolynomial
open PhysicalSource
variable {K : Type*} [Field K] [CharZero K]

def rowWeight (b : Base K) : Fin 4 → K :=
  ![G b*(b.z+1),b.z+1,(b.w+b.z)*(b.z+1)*(b.z+2),
    b.w*(b.z+1)*(b.z+2)]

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

end Brent.Paper2.Nonlinear.DonorPolynomial

namespace Brent.Paper2.Nonlinear.DonorReferenceDeterminant
open PhysicalSource
variable {K : Type*} [Field K] [CharZero K]

def referenceWeights (b : Base K) : Fin 4 → K :=
  ![G b,1,(b.w+b.z)*(b.z+2),b.w*(b.z+2)]

end Brent.Paper2.Nonlinear.DonorReferenceDeterminant

namespace Brent.Paper2.Nonlinear.DonorEvenPencilDeterminant
open PhysicalSource
variable {K : Type*} [Field K] [CharZero K]

def weights (b : Base K) : Fin 4 → K := DonorReferenceDeterminant.referenceWeights b

def diagonal (b : Base K) (x y : K) : Fin 4 → K :=
  ![-b.A*b.w*(b.A-b.T)*f b*x+(b.T+1)*(b.w+b.z)*W b*y,
    -b.A*b.w*(b.T+1)*x+(b.A-b.T)*(b.w+b.z)*y,
    b.A*b.z*((b.T+1)^2*b.w*(b.z+2)-4*b.T)*x -
      b.z*(b.A-b.T)*(b.T+1)*(b.w+b.z)*(b.z+2)*y,
    b.A*b.w*b.z*(b.A-b.T)*(b.T+1)*(b.z+2)*x-b.z*L b*y]

end Brent.Paper2.Nonlinear.DonorEvenPencilDeterminant

