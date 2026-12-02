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

def recvWeight (b : Base K) : Fin 4 → K :=
  ![b.z,b.z*G b,b.w,b.w+b.z]

def recvGraph (b : Base K) (h : Fin 2) : Fin 4 → K :=
  let A:=b.A; let T:=b.T; let z:=b.z; let w:=b.w
  let u:=(b.s+b.r)*(b.s*b.r+1)
  if h=0 then
    ![u*(w+z)*(z+2)*(A-T),
      -(T+1)*u*(w+z)*(z+2)*A*W b,
      u*L b,-(T+1)*u*(w+z)*(z+2)*A*(A-T)]
  else
    ![(T+1)*u*(z+2)*w,
      -u*f b*(z+2)*w*A*(A-T),
      (T+1)*u*(z+2)*w*(A-T),
      -u*A*((T+1)^2*w*(z+2)-4*T)]

def recvP (b : Base K) (h : Fin 2) : M4 (K := K) :=
  fun i j => recvWeight b i*DonorPolynomial.smallH b (Fin.castLE (by decide) h) i j-
    (if i=j then recvGraph b h i else 0)

def recvRaw (b : Base K) (h : Fin 2) : M4 (K := K) :=
  H b (Fin.castLE (by decide) h)-diag (Eprime b (Fin.castLE (by decide) h))

end Brent.Paper2.Nonlinear.SourceEvenDet
