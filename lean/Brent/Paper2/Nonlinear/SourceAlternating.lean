import Brent.Paper2.Nonlinear.SourceEvenDet
import Brent.Paper2.Nonlinear.PfaffianAdjugate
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
  rw [← SmallDet.det4_eq]
  simp [pf,entries,SkewProduct.pf,SkewProduct.skew,SmallDet.det4,
    SmallDet.det3,Matrix.mul_apply,Matrix.transpose_apply,
    Matrix.submatrix_apply,Fin.sum_univ_succ,Fin.succAbove,
    Fin.castSucc,Fin.succ] <;> ring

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

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Independent coefficient blocks. The (2,3) entry is an actual
source coefficient, not a fitted scalar. -/
theorem z_factor_entry (b : Base K) (i j : Fin 4) :
    b.r*zNumer b i j=zNumer b 2 3*tiny b i j := by
  fin_cases i <;> fin_cases j <;>
    simp [zNumer,p0,p1,gram,rd,cgNum,cgDen,tiny,SkewProduct.skew,
      SourceEvenDet.recvP,SourceEvenDet.recvWeight,SourceEvenDet.recvGraph,
      DonorPolynomial.P,DonorPolynomial.rowWeight,DonorPolynomial.graphPoly,
      DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
      G,G0,k,f,W,L,Matrix.mul_apply,Matrix.transpose_apply,
      Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply,Matrix.smul_apply,
      smul_eq_mul,Fin.sum_univ_succ] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem z23_flip (b : Base K) : zNumer (flip b) 2 3= -zNumer b 2 3 := by
  simp [zNumer,p0,p1,gram,rd,cgNum,cgDen,
    SourceEvenDet.recvP,SourceEvenDet.recvWeight,SourceEvenDet.recvGraph,
    DonorPolynomial.P,DonorPolynomial.rowWeight,DonorPolynomial.graphPoly,
    DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
    G,G0,k,f,W,L,flip,Matrix.mul_apply,Matrix.transpose_apply,
    Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply,Matrix.smul_apply,
    smul_eq_mul,Fin.sum_univ_succ] <;> ring

def zScale (b : Base K) : K := zNumer b 2 3/b.r
theorem zScale_flip (b : Base K) : zScale (flip b)=zScale b := by
  rw [zScale,zScale,z23_flip]
  change (-zNumer b 2 3)/(-b.r)=_
  simp

theorem z_factor (b : Base K) (hr : b.r≠0) :
    zNumer b=zScale b • tiny b := by
  ext i j
  have h := z_factor_entry b i j
  simp [zScale,Matrix.smul_apply,smul_eq_mul]
  field_simp [hr]
  linear_combination h

theorem tiny_pf (b : Base K) : pf (tiny (flip b))=pf (tiny b) := by
  simp [pf,entries,tiny,SkewProduct.pf,SkewProduct.skew,flip,k] <;> ring

def gram0 (b : Base K) : M4 (K := K) := gram (p0 b) (rr b) (p0 b)
def gram1 (b : Base K) : M4 (K := K) :=
  gram (p0 b) (rr b) (p1 b)+gram (p1 b) (rr b) (p0 b)
def gram2 (b : Base K) : M4 (K := K) := gram (p1 b) (rr b) (p1 b)
def gNumer (b : Base K) (x : K) : M4 (K := K) := gram (pencil b x) (rr b) (pencil b x)

theorem gram_expand (b : Base K) (x : K) :
    gNumer b x=gram0 b+x • gram1 b+x^2 • gram2 b := by
  simp only [gNumer,gram0,gram1,gram2,gram,pencil,Matrix.transpose_add,
    Matrix.transpose_smul,Matrix.mul_add,Matrix.add_mul,Matrix.smul_mul,
    Matrix.mul_smul,smul_add,smul_smul,pow_two]
  abel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem mixed0 (b : Base K) :
    mixed (gram0 (flip b)) (tiny (flip b))=mixed (gram0 b) (tiny b) := by
  simp [mixed,gram0,p0,gram,rr,tiny,SkewProduct.skew,
    SourceEvenDet.recvP,SourceEvenDet.recvWeight,SourceEvenDet.recvGraph,
    DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
    G,G0,k,f,W,L,flip,Matrix.mul_apply,Matrix.transpose_apply,
    Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_succ] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem mixed1 (b : Base K) :
    mixed (gram1 (flip b)) (tiny (flip b))=mixed (gram1 b) (tiny b) := by
  simp [mixed,gram1,p0,p1,gram,rr,tiny,SkewProduct.skew,
    SourceEvenDet.recvP,SourceEvenDet.recvWeight,SourceEvenDet.recvGraph,
    DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
    G,G0,k,f,W,L,flip,Matrix.mul_apply,Matrix.transpose_apply,
    Matrix.add_apply,Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul,
    Fin.sum_univ_succ] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem mixed2 (b : Base K) :
    mixed (gram2 (flip b)) (tiny (flip b))=mixed (gram2 b) (tiny b) := by
  simp [mixed,gram2,p1,gram,rr,tiny,SkewProduct.skew,
    SourceEvenDet.recvP,SourceEvenDet.recvWeight,SourceEvenDet.recvGraph,
    DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
    G,G0,k,f,W,L,flip,Matrix.mul_apply,Matrix.transpose_apply,
    Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_succ] <;> ring

theorem mixed_gram (b : Base K) (x : K) :
    mixed (gNumer (flip b) x) (tiny (flip b))=
      mixed (gNumer b x) (tiny b) := by
  rw [gram_expand,gram_expand]
  have he (a c d t : M4 (K := K)) (x : K) :
      mixed (a+x • c+x^2 • d) t=
        mixed a t+x*mixed c t+x^2*mixed d t := by
    simp [mixed,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] <;> ring
  rw [he,he,mixed0,mixed1,mixed2]

theorem rr_pf_flip (b : Base K) : pf (rr (flip b))=pf (rr b) := by
  simp [pf,entries,rr,SkewProduct.skew,SkewProduct.pf,flip,G,G0,k] <;> ring

theorem pencil_det_flip (b : Base K) (x : K) :
    (pencil (flip b) x).det=(pencil b x).det := by
  have he (p : Base K) : pencil p x=
      (-x) • SourceEvenDet.recvP p 0+p.A • SourceEvenDet.recvP p 1 := by
    unfold pencil p0 p1
    simp only [smul_neg,neg_smul]
    abel
  rw [he,he]
  exact (SourceEvenDet.receiver_poly b (-x) b.A).symm

theorem g_pf_flip (b : Base K) (x : K) :
    pf (gNumer (flip b) x)=pf (gNumer b x) := by
  have hp (p : Base K) :
      pf (gNumer p x)=(pencil p x).det*pf (rr p) := by
    unfold gNumer gram rr
    rw [pf_congruence]
    rfl
  rw [hp,hp,pencil_det_flip,rr_pf_flip]

theorem z_pf_flip (b : Base K) (hr : b.r≠0) :
    pf (zNumer (flip b))=pf (zNumer b) := by
  rw [z_factor _ (neg_ne_zero.mpr hr),z_factor b hr,
    pf_smul,pf_smul,zScale_flip,tiny_pf]

theorem gz_mixed_flip (b : Base K) (hr : b.r≠0) (x : K) :
    mixed (gNumer (flip b) x) (zNumer (flip b))=
      mixed (gNumer b x) (zNumer b) := by
  rw [z_factor _ (neg_ne_zero.mpr hr),z_factor b hr]
  have he (a c : M4 (K := K)) (v : K) : mixed a (v • c)=v*mixed a c := by
    simp [mixed,Matrix.smul_apply,smul_eq_mul] <;> ring
  rw [he,he,zScale_flip,mixed_gram]

end Brent.Paper2.Nonlinear.SourceAlternating
