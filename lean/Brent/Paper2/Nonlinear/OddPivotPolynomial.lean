import Brent.Paper2.Nonlinear.ActualPureCubic

/-! Pure quadratic determinant coefficient in the denominator-cleared
physical alternating pencil. This is the coefficient relevant to the
common c²d subtraction, not the raw odd commutator coefficient. -/
namespace Brent.Paper2.Nonlinear.OddPivot
open PhysicalSource SourceAlternating
open Receiving.ActualCubic
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def quad (A B : M4 (K:=K)) : K :=
  (coeff A B 0).cc

theorem cc_extract (A B C : M4 (K:=K)) :
    2*(coeff A B C).cc =
      (A+(1 : K) • B).det+(A+(-1 : K) • B).det-
        2*A.det-2*B.det := by
  have h (t : K) : (A+t • B).det =
      A.det+(coeff A B C).c*t+(coeff A B C).cc*t^2+
        (coeff A B C).ccc*t^3+t^4*B.det := by
    simpa [CubicReduction.eval,SmallDet.det4_eq,Matrix.det_smul,
      add_assoc] using det_expand A B C t 0
  rw [h 1,h (-1)]
  ring

theorem dd_extract (A B C : M4 (K:=K)) :
    2*(coeff A B C).dd =
      (A+(1 : K) • C).det+(A+(-1 : K) • C).det-
        2*A.det-2*C.det := by
  have h (t : K) : (A+t • C).det =
      A.det+(coeff A B C).d*t+(coeff A B C).dd*t^2+
        (coeff A B C).ddd*t^3+t^4*C.det := by
    simpa [CubicReduction.eval,SmallDet.det4_eq,Matrix.det_smul,
      add_assoc] using det_expand A B C 0 t
  rw [h 1,h (-1)]
  ring

theorem quad_extract (A B : M4 (K:=K)) :
    2*quad A B=(A+(1 : K) • B).det+(A+(-1 : K) • B).det-
      2*A.det-2*B.det :=
  cc_extract A B 0

theorem cc_eq_quad (A B C : M4 (K:=K)) :
    (coeff A B C).cc=quad A B := by
  apply mul_left_cancel₀ (show (2 : K)≠0 by norm_num)
  rw [cc_extract,quad_extract]

theorem dd_eq_quad (A B C : M4 (K:=K)) :
    (coeff A B C).dd=quad A C := by
  apply mul_left_cancel₀ (show (2 : K)≠0 by norm_num)
  rw [dd_extract,quad_extract]

theorem quad_left_mul (L A B : M4 (K:=K)) :
    quad (L*A) (L*B)=L.det*quad A B := by
  apply mul_left_cancel₀ (show (2 : K)≠0 by norm_num)
  rw [quad_extract]
  simp only [← Matrix.mul_smul,← Matrix.mul_add,Matrix.det_mul]
  rw [show (2 : K)*(L.det*quad A B)=L.det*(2*quad A B) by ring,
    quad_extract]
  ring

theorem quad_right_mul (L A B : M4 (K:=K)) :
    quad (A*L) (B*L)=L.det*quad A B := by
  apply mul_left_cancel₀ (show (2 : K)≠0 by norm_num)
  rw [quad_extract]
  simp only [← Matrix.smul_mul,← Matrix.add_mul,Matrix.det_mul]
  rw [show (2 : K)*(L.det*quad A B)=L.det*(2*quad A B) by ring,
    quad_extract]
  ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem quad_scale (a b : K) (A B : M4 (K:=K)) :
    quad (a • A) (b • B)=a^2*b^2*quad A B := by
  simp [quad,coeff,rowDet,SmallDet.det4,SmallDet.det3,
    Matrix.smul_apply,Matrix.submatrix_apply,smul_eq_mul,
    Fin.sum_univ_succ,Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem quad_line (A B Z : M4 (K:=K)) (x : K) :
    quad (A+x • B) Z =
      quad A Z+x*(quad (A+B) Z-quad A Z-quad B Z)+x^2*quad B Z := by
  simp [quad,coeff,rowDet,SmallDet.det4,SmallDet.det3,
    Matrix.add_apply,Matrix.smul_apply,Matrix.submatrix_apply,smul_eq_mul,
    Fin.sum_univ_succ,Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

def rawW0 (b : Base K) : M4 (K:=K) := gram (p0 b) (rr b) (p1 b)
def rawW1 (b : Base K) : M4 (K:=K) := gram (p1 b) (rr b) (p1 b)
def rawW (b : Base K) (x : K) : M4 (K:=K) := gram (pencil b x) (rr b) (p1 b)

theorem rawW_expand (b : Base K) (x : K) :
    rawW b x=rawW0 b+x • rawW1 b := by
  simp [rawW,rawW0,rawW1,pencil,gram,Matrix.transpose_add,
    Matrix.transpose_smul,Matrix.add_mul,Matrix.smul_mul]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- The three identities below are independent polynomial identities,
with integer coefficients in A,T,s,r,z,w. The tiny alternating matrix
is the exact zNumer factor, not an independently selected matrix.
They deliberately retain the unsymmetrized cross Gram matrix. -/
theorem quad0_flip (b : Base K) :
    quad (rawW0 (flip b)) (tiny (flip b))=quad (rawW0 b) (tiny b) := by
  simp [quad,coeff,rowDet,rawW0,p0,p1,gram,rr,tiny,SkewProduct.skew,
    SourceEvenDet.recvP,SourceEvenDet.recvWeight,SourceEvenDet.recvGraph,
    DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
    G,G0,k,f,W,L,PhysicalSource.flip,SmallDet.det4,SmallDet.det3,Matrix.mul_apply,
    Matrix.transpose_apply,Matrix.submatrix_apply,Matrix.smul_apply,
    Matrix.neg_apply,Matrix.sub_apply,smul_eq_mul,Fin.sum_univ_succ,
    Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem quad1_flip (b : Base K) :
    quad (rawW1 (flip b)) (tiny (flip b))=quad (rawW1 b) (tiny b) := by
  simp [quad,coeff,rowDet,rawW1,p1,gram,rr,tiny,SkewProduct.skew,
    SourceEvenDet.recvP,SourceEvenDet.recvWeight,SourceEvenDet.recvGraph,
    DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
    G,G0,k,f,W,L,PhysicalSource.flip,SmallDet.det4,SmallDet.det3,Matrix.mul_apply,
    Matrix.transpose_apply,Matrix.submatrix_apply,Matrix.smul_apply,
    Matrix.neg_apply,Matrix.sub_apply,smul_eq_mul,Fin.sum_univ_succ,
    Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem quad01_flip (b : Base K) :
    quad (rawW0 (flip b)+rawW1 (flip b)) (tiny (flip b))=
      quad (rawW0 b+rawW1 b) (tiny b) := by
  simp [quad,coeff,rowDet,rawW0,rawW1,p0,p1,gram,rr,tiny,SkewProduct.skew,
    SourceEvenDet.recvP,SourceEvenDet.recvWeight,SourceEvenDet.recvGraph,
    DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
    G,G0,k,f,W,L,PhysicalSource.flip,SmallDet.det4,SmallDet.det3,Matrix.mul_apply,
    Matrix.transpose_apply,Matrix.submatrix_apply,Matrix.smul_apply,
    Matrix.add_apply,Matrix.neg_apply,Matrix.sub_apply,smul_eq_mul,
    Fin.sum_univ_succ,Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

theorem quad_flip (b : Base K) (x : K) :
    quad (rawW (flip b) x) (tiny (flip b))=
      quad (rawW b x) (tiny b) := by
  rw [rawW_expand,rawW_expand,quad_line,quad_line,
    quad0_flip,quad1_flip,quad01_flip]

end Brent.Paper2.Nonlinear.OddPivot
