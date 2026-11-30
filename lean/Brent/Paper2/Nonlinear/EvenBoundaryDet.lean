import Brent.Paper2.Nonlinear.PairingOpen
import Brent.Paper2.Nonlinear.SmallDet

/-! Exact equality of the two homogeneous even-pencil block
determinants of the original H source. This is the full-base
identity needed to place the u=0 receiving section on the cubic.
The proof expands the four-by-four determinant in the independent
variables A,T,s,r and the pencil coordinate x. -/
namespace Brent.Paper2.Nonlinear.PhysicalSource
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem Hpoly_even_det (b : Base K) (x : K) :
    (H0 b+x • H1 b).det=(H0 (flip b)+x • H1 (flip b)).det := by
  rw [← SmallDet.det4_eq,← SmallDet.det4_eq]
  simp [SmallDet.det4,SmallDet.det3,H0,H1,flip,Fin.sum_univ_four,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.submatrix_apply,
    Fin.succAbove,Fin.succ,Fin.castSucc] <;> ring

theorem sourceDen_flip (b : Base K) : sourceDen (flip b)= -sourceDen b := by
  simp [sourceDen,flip,k]
  ring

theorem H_even_det (b : Base K) (x : K) :
    (H b 0+x • H b 1).det=(H (flip b) 0+x • H (flip b) 1).det := by
  have he : H b 0+x • H b 1=(sourceDen b)⁻¹ • (H0 b+x • H1 b) := by
    ext i j
    simp [H,Hpoly,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,div_eq_mul_inv]
    ring
  have hf : H (flip b) 0+x • H (flip b) 1=
      (sourceDen (flip b))⁻¹ • (H0 (flip b)+x • H1 (flip b)) := by
    ext i j
    simp [H,Hpoly,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,div_eq_mul_inv]
    ring
  rw [he,hf,Matrix.det_smul,Matrix.det_smul,Fintype.card_fin,
    Hpoly_even_det,sourceDen_flip,inv_neg,neg_pow]
  norm_num

end Brent.Paper2.Nonlinear.PhysicalSource
