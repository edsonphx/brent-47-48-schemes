import Brent.Paper2.Nonlinear.PairingOpen
import Brent.Paper2.Nonlinear.EvenPencilDeterminant
import Mathlib.Tactic.FieldSimp

/-! Exact equality of the two homogeneous even-pencil block
determinants of the original H source. This is the full-base
identity needed to place the u=0 receiving section on the cubic.
The proof expands the four-by-four determinant in the independent
variables A,T,s,r and the pencil coordinate x. -/
namespace Brent.Paper2.Nonlinear.PhysicalSource
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]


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

/-- After cancellation of the original source gauge, the complete even
pencil determinant is independent of the frame parameters `s,r` and of
both graph coordinates. All denominator exclusions are the original
physical source open. -/
theorem H_pencil_det (b : Base K) (u : UnitOpen b) (x y : K) :
    (x • H b 0+y • H b 1).det =
      evenPencilProduct b x y/(256*b.T*(b.A+1)^2) := by
  have he : x • H b 0+y • H b 1 =
      (sourceDen b)⁻¹ • (x • H0 b+y • H1 b) := by
    ext i j
    simp [H,Hpoly,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,div_eq_mul_inv]
    ring
  rw [he,Matrix.det_smul,Fintype.card_fin,Hpoly_pencil_det]
  unfold sourceDen k
  field_simp [u.A,u.T,u.A1,u.k,u.sr,u.sr1]
  ring

/-- The original even reference has a constant determinant throughout the
physical source open; this unit does not depend on an anchor computation. -/
theorem H_reference_det (b : Base K) (u : UnitOpen b) :
    (H b 0+H b 1).det = (256 : K)⁻¹ := by
  have h := H_pencil_det b u 1 1
  simp only [one_smul] at h
  rw [h]
  unfold evenPencilProduct
  field_simp [u.T,u.A1]
  ring

/-- No separate determinant hypothesis is needed for the original total
reference in the canonical source chart. -/
theorem H_reference_nonzero (b : Base K) (u : UnitOpen b) :
    (H b 0+H b 1).det ≠ 0 := by
  rw [H_reference_det b u]
  norm_num


end Brent.Paper2.Nonlinear.PhysicalSource
