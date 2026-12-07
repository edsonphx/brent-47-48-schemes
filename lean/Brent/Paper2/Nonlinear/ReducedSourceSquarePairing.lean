import Brent.Paper2.Nonlinear.ReducedSourcePairing

/-! The remaining square contraction of the original sparse source pencil. -/
namespace Brent.Paper2.Nonlinear.ReducedSourcePairing
open PhysicalSource
variable {K : Type*} [Field K] [CharZero K]
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def zeroCoefficient (b : Base K) : K :=
  -2*b.A*(b.A*b.T*b.r*b.s^2+b.A*b.T*b.s+b.A*b.r^2*b.s+
    b.A*b.r*b.s^2-b.T^2*b.r-b.T^2*b.s-b.T*b.r^2*b.s-b.T*b.r)

def zeroCorrection (b : Base K) : M4 (K := K) :=
  SkewProduct.skew ![0,b.s*(b.A-b.T)*(b.r+1),0,
    -b.A*b.r*(b.T+1)*(b.s-1),0,0]

theorem zero_source (b : Base K) :
    row0 b*DonorPolynomial.smallH0 b =
      zeroCoefficient b • shape b+
        (4*b.A*b.T*sourceFactor b) • zeroCorrection b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [row0,DonorPolynomial.smallH0,zeroCoefficient,sourceFactor,
      shape,zeroCorrection,SkewProduct.skew,k,Matrix.mul_apply,
      Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_succ] <;> ring

end Brent.Paper2.Nonlinear.ReducedSourcePairing
