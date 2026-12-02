import Brent.Paper2.Nonlinear.SourceEvenDet
import Brent.Paper2.Nonlinear.PfaffianAdjugate
import Brent.Paper2.Nonlinear.PfaffianCongruenceWords
import Mathlib.Tactic.LinearCombination

/-! The C191 alternating pencil in a reduced common column gauge.
All source tests below are exact polynomial comparisons in the six
physical variables. The weighted alternating numerator is proportional
to a six-entry matrix with at most four monomials in each entry.
The mixed Pfaffian tests are separated by the degree of the root
variable to avoid expanding a large rational function. -/
namespace Brent.Paper2.Nonlinear.SourceAlternating
open PhysicalSource
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]

def entries (M : M4 (K:=K)) : Fin 6 → K :=
  ![M 0 1,M 0 2,M 0 3,M 1 2,M 1 3,M 2 3]

def pf (M : M4 (K:=K)) : K := SkewProduct.pf (entries M)
def mixed (M N : M4 (K:=K)) : K :=
  M 0 1*N 2 3+N 0 1*M 2 3-M 0 2*N 1 3-N 0 2*M 1 3+
    M 0 3*N 1 2+N 0 3*M 1 2

theorem pf_add (M N : M4 (K:=K)) (x : K) :
    pf (M+x • N)=pf M+x*mixed M N+x^2*pf N := by
  simp [pf,entries,SkewProduct.pf,mixed,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul] <;> ring

theorem pf_smul (a : K) (M : M4 (K:=K)) : pf (a • M)=a^2*pf M := by
  simp [pf,entries,SkewProduct.pf,Matrix.smul_apply,smul_eq_mul] <;> ring

theorem mixed_smul (a b : K) (M N : M4 (K:=K)) :
    mixed (a • M) (b • N)=a*b*mixed M N := by
  simp [mixed,Matrix.smul_apply,smul_eq_mul] <;> ring

theorem pf_congruence (M : M4 (K:=K)) (o : Fin 6 → K) :
    pf (M.transpose*SkewProduct.skew o*M)=M.det*SkewProduct.pf o := by
  exact PfaffianCongruenceWords.pf_congruence M o

theorem skew_of_transpose (M : M4 (K:=K)) (h : M.transpose= -M) :
    M=SkewProduct.skew (entries M) := by
  ext i j
  have he := congrArg (fun X : M4 (K := K) => X j i) h
  fin_cases i <;> fin_cases j <;>
    simp [entries,SkewProduct.skew,Matrix.transpose_apply,Matrix.neg_apply] at he ⊢ <;>
    first | rfl | linear_combination he | linear_combination he / 2

def rrFactor (b : Base K) : K :=
  b.z*(b.w+b.z)*b.w*(b.z+1)^2*(b.z+2)^2*b.T^3*b.A^2*
    (b.A+1)^3*k b^3*G b
def rdFactor (b : Base K) : K :=
  (b.z+1)*(b.w+b.z)*(b.z+2)*b.w*b.T^2*b.A*
    (b.A+1)^2*k b^2*G b

def rr (b : Base K) : M4 (K := K) :=
  SkewProduct.skew ![0,b.s*(b.r+1)*(b.w+b.z)*G b,
    -b.r*(b.s-1)*b.w*G b,b.r*(b.s-1)*(b.w+b.z),b.r*(b.r+1)*b.w,0]
def rd (b : Base K) : M4 (K := K) :=
  let a := b.s*(b.r+1)
  let c := b.r*(b.s-1)
  let d := b.r*(b.r+1)
  let e := b.z*(b.z+2)
  !![0,0,a*b.w*G b,-c*(b.w+b.z)*G b;
    0,0,c*b.w,d*(b.w+b.z);
    -a*e*(b.w+b.z),-c*e*(b.w+b.z)*G b,0,0;
    c*e*b.w,-d*e*b.w*G b,0,0]

theorem rr_binding (b : Base K) :
    Matrix.diagonal (SourceEvenDet.recvRow b)*omega b*
      Matrix.diagonal (SourceEvenDet.recvRow b)=rrFactor b • rr b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rrFactor,rr,SourceEvenDet.recvRow,omega,SkewProduct.skew,
      Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.smul_apply,smul_eq_mul] <;> ring

theorem rd_binding (b : Base K) :
    Matrix.diagonal (SourceEvenDet.recvRow b)*omega b*
      Matrix.diagonal (DonorPolynomial.rowScale b)=rdFactor b • rd b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rdFactor,rd,SourceEvenDet.recvRow,DonorPolynomial.rowScale,omega,
      Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.smul_apply,smul_eq_mul] <;> ring

def p0 (b : Base K) : M4 (K := K) := b.A • SourceEvenDet.recvP b 1
def p1 (b : Base K) : M4 (K := K) := -SourceEvenDet.recvP b 0
def pencil (b : Base K) (x : K) : M4 (K := K) := p0 b+x • p1 b
def gram (a o b : M4 (K:=K)) : M4 (K := K) := a.transpose*o*b

def cgNum (b : Base K) : K :=
  (b.A-b.T)^2*(b.w+b.z)^2*(b.z+2)-
    b.A*(b.T+1)^2*b.w^2*(b.z+2)-4*b.A*b.T*b.z
def cgDen (b : Base K) : K := b.w*(b.A-b.T)*(b.T+1)*(b.w+b.z)*(b.z+2)

def zNumer (b : Base K) : M4 (K := K) :=
  cgDen b • gram (p0 b) (rd b) (DonorPolynomial.P b 0)-
  cgNum b • gram (p0 b) (rd b) (DonorPolynomial.P b 1)-
  (b.A*cgDen b) • gram (p1 b) (rd b) (DonorPolynomial.P b 1)

def tiny (b : Base K) : M4 (K := K) :=
  SkewProduct.skew ![-4*(b.A+1)*k b*b.s*b.r,
    2*b.s*(b.T*b.r+1),-2*b.r*(b.A*b.s+b.T),
    -2*b.r*(b.A+b.T*b.s),-2*b.A*b.r*(b.T+b.r),b.r]

end Brent.Paper2.Nonlinear.SourceAlternating
