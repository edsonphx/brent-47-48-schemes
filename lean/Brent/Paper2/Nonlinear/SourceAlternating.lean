import Brent.Paper2.Nonlinear.SourceAlternatingWeighted

/-! Consequences of the exact weighted source numerator and the original
mixed Pfaffian identities in the common physical column gauge. -/
namespace Brent.Paper2.Nonlinear.SourceAlternating
open PhysicalSource
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]

def zScale (b : Base K) : K := zNumer b 2 3/b.r
theorem zScale_flip (b : Base K) : zScale (PhysicalSource.flip b)=zScale b := by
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

theorem tiny_pf (b : Base K) : pf (tiny (PhysicalSource.flip b))=pf (tiny b) := by
  simp [pf,entries,tiny,SkewProduct.pf,SkewProduct.skew,PhysicalSource.flip,k] <;> ring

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
    mixed (gram0 (PhysicalSource.flip b)) (tiny (PhysicalSource.flip b))=mixed (gram0 b) (tiny b) := by
  simp [mixed,gram0,p0,gram,rr,tiny,SkewProduct.skew,
    SourceEvenDet.recvP,SourceEvenDet.recvWeight,SourceEvenDet.recvGraph,
    DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
    G,G0,k,f,W,L,PhysicalSource.flip,Matrix.mul_apply,Matrix.transpose_apply,
    Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_succ] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem mixed1 (b : Base K) :
    mixed (gram1 (PhysicalSource.flip b)) (tiny (PhysicalSource.flip b))=mixed (gram1 b) (tiny b) := by
  simp [mixed,gram1,p0,p1,gram,rr,tiny,SkewProduct.skew,
    SourceEvenDet.recvP,SourceEvenDet.recvWeight,SourceEvenDet.recvGraph,
    DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
    G,G0,k,f,W,L,PhysicalSource.flip,Matrix.mul_apply,Matrix.transpose_apply,
    Matrix.add_apply,Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul,
    Fin.sum_univ_succ] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem mixed2 (b : Base K) :
    mixed (gram2 (PhysicalSource.flip b)) (tiny (PhysicalSource.flip b))=mixed (gram2 b) (tiny b) := by
  simp [mixed,gram2,p1,gram,rr,tiny,SkewProduct.skew,
    SourceEvenDet.recvP,SourceEvenDet.recvWeight,SourceEvenDet.recvGraph,
    DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
    G,G0,k,f,W,L,PhysicalSource.flip,Matrix.mul_apply,Matrix.transpose_apply,
    Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_succ] <;> ring

theorem mixed_gram (b : Base K) (x : K) :
    mixed (gNumer (PhysicalSource.flip b) x) (tiny (PhysicalSource.flip b))=
      mixed (gNumer b x) (tiny b) := by
  rw [gram_expand,gram_expand]
  have he (a c d t : M4 (K := K)) (x : K) :
      mixed (a+x • c+x^2 • d) t=
        mixed a t+x*mixed c t+x^2*mixed d t := by
    simp [mixed,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] <;> ring
  rw [he,he,mixed0,mixed1,mixed2]

theorem rr_pf_flip (b : Base K) : pf (rr (PhysicalSource.flip b))=pf (rr b) := by
  simp [pf,entries,rr,SkewProduct.skew,SkewProduct.pf,PhysicalSource.flip,G,G0,k] <;> ring

theorem pencil_det_flip (b : Base K) (x : K) :
    (pencil (PhysicalSource.flip b) x).det=(pencil b x).det := by
  have he (p : Base K) : pencil p x=
      (-x) • SourceEvenDet.recvP p 0+p.A • SourceEvenDet.recvP p 1 := by
    unfold pencil p0 p1
    simp only [smul_neg,neg_smul]
    abel
  rw [he,he]
  exact (SourceEvenDet.receiver_poly b (-x) b.A).symm

theorem g_pf_flip (b : Base K) (x : K) :
    pf (gNumer (PhysicalSource.flip b) x)=pf (gNumer b x) := by
  have hp (p : Base K) :
      pf (gNumer p x)=(pencil p x).det*pf (rr p) := by
    unfold gNumer gram rr
    rw [pf_congruence]
    rfl
  rw [hp,hp,pencil_det_flip,rr_pf_flip]

theorem z_pf_flip (b : Base K) (hr : b.r≠0) :
    pf (zNumer (PhysicalSource.flip b))=pf (zNumer b) := by
  rw [z_factor _ (neg_ne_zero.mpr hr),z_factor b hr,
    pf_smul,pf_smul,zScale_flip,tiny_pf]

theorem gz_mixed_flip (b : Base K) (hr : b.r≠0) (x : K) :
    mixed (gNumer (PhysicalSource.flip b) x) (zNumer (PhysicalSource.flip b))=
      mixed (gNumer b x) (zNumer b) := by
  rw [z_factor _ (neg_ne_zero.mpr hr),z_factor b hr]
  have he (a c : M4 (K := K)) (v : K) : mixed a (v • c)=v*mixed a c := by
    simp [mixed,Matrix.smul_apply,smul_eq_mul] <;> ring
  rw [he,he,zScale_flip,mixed_gram]

end Brent.Paper2.Nonlinear.SourceAlternating
