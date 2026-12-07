import Brent.Paper2.Nonlinear.ReducedEvenPencil

/-! The original reduced source blocks and receiving pencil coefficients.
These definitions are shared without importing determinant or binding proofs. -/
namespace Brent.Paper2.Nonlinear.DonorPolynomial
open PhysicalSource
variable {K : Type*} [Field K] [CharZero K]

def smallH (b : Base K) (h : Fin 4) : M4 (K := K) :=
  if h=0 then smallH0 b else if h=1 then smallH1 b else
    fun i j => (if j=2 then 1 else -1) *
      (if h=2 then smallH0 (flipT b) else smallH1 (flipT b)) i j

end Brent.Paper2.Nonlinear.DonorPolynomial

namespace Brent.Paper2.Nonlinear.SourceEvenDet
open PhysicalSource
variable {K : Type*} [Field K] [CharZero K]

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

end Brent.Paper2.Nonlinear.SourceEvenDet
