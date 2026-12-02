import Brent.Paper2.Nonlinear.ReducedEvenPencil
import Brent.Paper2.Nonlinear.SkewProduct

/-! Polynomial source contractions used before the graph factors are expanded.
These identities hold for every original source base, including degenerate
values; no open-chart assumption or parameter specialization is used. -/
namespace Brent.Paper2.Nonlinear.ReducedSourcePairing
open PhysicalSource
variable {K : Type*} [Field K] [CharZero K]
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def sourceFactor (b : Base K) : K := (b.s+b.r)*(b.s*b.r+1)

def core (b : Base K) : M4 (K := K) :=
  SkewProduct.skew ![0,b.s*(b.r+1),-b.r*(b.s-1),
    b.r*(b.s-1),b.r*(b.r+1),0]

def row0 (b : Base K) : M4 (K := K) :=
  let A := b.A; let T := b.T; let s := b.s; let r := b.r
  !![0,-4*r*s*(A+1)*(A-T)*k b,0,-2*r*(A*s+T);
    -4*r*s*(T+1)*A*(A+1)*k b,0,0,-2*r*A*(T+r);
    2*s*(T+1)*(T*r+1)*A,2*r*(A-T)*(A+T*s),0,r;
    -2*r*(T+1)*A*(A*s+T),2*r*(T+r)*A*(A-T),0,0]

def row1 (b : Base K) : M4 (K := K) :=
  let A := b.A; let T := b.T; let s := b.s; let r := b.r
  !![0,-4*r*s*(T+1)*(A+1)*k b,-2*s*(T*r+1),0;
    4*r*s*(A+1)*(A-T)*k b,0,2*r*(A+T*s),0;
    -2*s*(T*r+1)*(A-T),2*r*(T+1)*(A+T*s),0,0;
    2*r*(A-T)*(A*s+T),2*r*(T+1)*(T+r)*A,r,0]

theorem smallH0_transpose_core (b : Base K) :
    (DonorPolynomial.smallH0 b).transpose*core b =
      sourceFactor b • row0 b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [DonorPolynomial.smallH0,core,row0,sourceFactor,
      SkewProduct.skew,k,Matrix.mul_apply,Matrix.transpose_apply,
      Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_succ] <;> ring

theorem smallH1_transpose_core (b : Base K) :
    (DonorPolynomial.smallH1 b).transpose*core b =
      sourceFactor b • row1 b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [DonorPolynomial.smallH1,core,row1,sourceFactor,
      SkewProduct.skew,k,Matrix.mul_apply,Matrix.transpose_apply,
      Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_succ] <;> ring

def shape (b : Base K) : M4 (K := K) :=
  SkewProduct.skew ![-4*(b.A+1)*k b*b.s*b.r,
    2*b.s*(b.T*b.r+1),-2*b.r*(b.A*b.s+b.T),
    -2*b.r*(b.A+b.T*b.s),-2*b.A*b.r*(b.T+b.r),b.r]

def sumCoefficient (b : Base K) : K :=
  2*((b.A^2-b.T^2)*b.r*(b.s^2-1)+
    b.A*(b.T^2-1)*b.s*(b.r^2-1))

def squareCoefficient (b : Base K) : K :=
  -2*(b.A*b.T*b.s*b.r^2+b.A*b.T*b.r+b.A*b.s+b.A*b.r-
    b.T^2*b.s^2*b.r-b.T^2*b.s*b.r^2-b.T*b.s^2*b.r-b.T*b.s)

def crossCorrection (b : Base K) : M4 (K := K) :=
  SkewProduct.skew ![0,b.s*(b.r+1)*(b.T+1),
    b.r*(b.s-1)*(b.A-b.T),b.r*(b.s-1)*(b.A-b.T),
    b.A*b.r*(b.r+1)*(b.T+1),0]

def squareCorrection (b : Base K) : M4 (K := K) :=
  SkewProduct.skew ![0,0,b.r*(b.s-1)*(b.T+1),0,
    -b.r*(b.r+1)*(b.A-b.T),0]

theorem mixed_source (b : Base K) :
    row1 b*DonorPolynomial.smallH0 b+row0 b*DonorPolynomial.smallH1 b =
      sumCoefficient b • shape b+
        (4*b.A*b.T*sourceFactor b) • crossCorrection b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [row0,row1,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
      sumCoefficient,sourceFactor,shape,crossCorrection,SkewProduct.skew,k,
      Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      Fin.sum_univ_succ] <;> ring

theorem square_source (b : Base K) :
    row1 b*DonorPolynomial.smallH1 b =
      squareCoefficient b • shape b+
        (4*b.A*b.T*sourceFactor b) • squareCorrection b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [row1,DonorPolynomial.smallH1,squareCoefficient,sourceFactor,
      shape,squareCorrection,SkewProduct.skew,k,Matrix.mul_apply,
      Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_succ] <;> ring

end Brent.Paper2.Nonlinear.ReducedSourcePairing
