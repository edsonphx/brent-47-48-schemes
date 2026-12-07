import Brent.Paper2.Nonlinear.ReducedEvenPencil
import Mathlib.Tactic.FieldSimp

/-! Complete characteristic-zero determinant certificate for the original
homogeneous even source pencil. The formula retains every physical gauge
factor and does not specialize any of the six source coordinates. -/
namespace Brent.Paper2.Nonlinear.PhysicalSource
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]

/-- The complete homogeneous even-pencil factor.  It depends only on the
physical moduli `A,T` and the two pencil coordinates. -/
def evenPencilProduct (b : Base K) (x y : K) : K :=
  x*y*((b.A-b.T)*x+(b.T+1)*y)*(b.A*(b.T+1)*x-(b.A-b.T)*y)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Exact factorization over the full characteristic-zero physical base.
The fourth powers record every source gauge factor explicitly. -/
theorem Hpoly_pencil_det (b : Base K) (x y : K) :
    (x • H0 b+y • H1 b).det =
      (b.A^4*b.T^3*(b.A+1)^2*(k b)^4*(b.s+b.r)^4*(b.s*b.r+1)^4/256)*
        evenPencilProduct b x y := by
  rw [H_reduced_factor,Matrix.det_smul,Fintype.card_fin,
    Matrix.det_mul,Matrix.det_mul,reduced_even_factor,
    Matrix.det_mul,Matrix.det_mul,evenRowDirections_det,evenPencilCore_det]
  simp [Matrix.det_diagonal,evenRow,evenColumn,evenPencilProduct,
    Fin.prod_univ_succ]
  generalize b.s+b.r=sr
  generalize b.s*b.r+1=sr1
  generalize b.A+1=A1
  ring

theorem Hpoly_even_det (b : Base K) (x : K) :
    (H0 b+x • H1 b).det=(H0 (flip b)+x • H1 (flip b)).det := by
  have h := Hpoly_pencil_det b 1 x
  have hf := Hpoly_pencil_det (flip b) 1 x
  simp only [one_smul] at h hf
  rw [h,hf]
  have hs : (-b.s + -b.r)^4=(b.s+b.r)^4 := by
    rw [← neg_add,neg_pow]
    norm_num
  simp only [evenPencilProduct,flip,k,neg_mul_neg,hs]


/-- The unnormalized source reference carries precisely the original
fourth power of the source denominator. -/
theorem Hpoly_reference_det (b : Base K) :
    (H0 b+H1 b).det=(sourceDen b)^4/256 := by
  have h := Hpoly_pencil_det b 1 1
  simp only [one_smul] at h
  rw [h]
  have he : evenPencilProduct b 1 1=b.T*(b.A+1)^2 := by
    simp only [evenPencilProduct,one_mul,mul_one]
    ring
  rw [he]
  simp only [sourceDen,mul_pow]
  generalize b.s+b.r=sr
  generalize b.s*b.r+1=sr1
  generalize b.A+1=A1
  ring

/-- On the exact source-denominator open, the physical reference has
constant determinant. No condition on the graph coordinates is needed. -/
theorem H_reference_det_of_sourceDen (b : Base K) (h : sourceDen b ≠ 0) :
    (H b 0+H b 1).det=(256 : K)⁻¹ := by
  have he : H b 0+H b 1=(sourceDen b)⁻¹ • (H0 b+H1 b) := by
    ext i j
    simp [H,Hpoly,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,div_eq_mul_inv]
    ring
  rw [he,Matrix.det_smul,Fintype.card_fin,Hpoly_reference_det]
  field_simp [h]
  <;> ring

/-- The physical source reference is a unit throughout its visible domain. -/
theorem H_reference_nonzero_of_sourceDen (b : Base K) (h : sourceDen b ≠ 0) :
    (H b 0+H b 1).det≠0 := by
  rw [H_reference_det_of_sourceDen b h]
  norm_num


/-- The entire physical even pencil is determined on the visible source
open. The auxiliary graph denominators are absent from this identity. -/
theorem H_pencil_det_of_sourceDen (b : Base K) (h : sourceDen b ≠ 0) (x y : K) :
    (x • H b 0+y • H b 1).det =
      evenPencilProduct b x y/(256*b.T*(b.A+1)^2) := by
  let c : K := (sourceDen b)⁻¹^4 *
    (b.A^4*b.T^3*(b.A+1)^2*(k b)^4*(b.s+b.r)^4*(b.s*b.r+1)^4/256)
  have hd (x y : K) : (x • H b 0+y • H b 1).det=c*evenPencilProduct b x y := by
    have he : x • H b 0+y • H b 1=(sourceDen b)⁻¹ • (x • H0 b+y • H1 b) := by
      ext i j
      simp [H,Hpoly,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,div_eq_mul_inv]
      ring
    rw [he,Matrix.det_smul,Fintype.card_fin,Hpoly_pencil_det]
    exact (mul_assoc _ _ _).symm
  have hc := hd 1 1
  simp only [one_smul,H_reference_det_of_sourceDen b h] at hc
  have hp : evenPencilProduct b 1 1=b.T*(b.A+1)^2 := by
    simp only [evenPencilProduct,one_mul,mul_one]
    ring
  rw [hp] at hc
  have hn : b.T*(b.A+1)^2 ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hc
    exact (inv_ne_zero (by norm_num : (256 : K) ≠ 0)) hc
  have he : c=(256 : K)⁻¹/(b.T*(b.A+1)^2) :=
    (eq_div_iff hn).mpr hc.symm
  rw [hd,he]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring


end Brent.Paper2.Nonlinear.PhysicalSource
