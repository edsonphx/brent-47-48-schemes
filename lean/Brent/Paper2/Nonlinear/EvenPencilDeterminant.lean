import Brent.Paper2.Nonlinear.PhysicalSource
import Brent.Paper2.Nonlinear.SmallDet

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

/-- Exact factorization over the full characteristic-zero physical base.
The fourth powers record every source gauge factor explicitly. -/
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem Hpoly_pencil_det (b : Base K) (x y : K) :
    (x • H0 b+y • H1 b).det =
      (b.A^4*b.T^3*(b.A+1)^2*(k b)^4*(b.s+b.r)^4*(b.s*b.r+1)^4/256)*
        evenPencilProduct b x y := by
  rw [← SmallDet.det4_eq]
  simp [SmallDet.det4,SmallDet.det3,H0,H1,evenPencilProduct,k,Fin.sum_univ_four,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.submatrix_apply,
    Fin.succAbove,Fin.succ,Fin.castSucc] <;> ring

theorem Hpoly_even_det (b : Base K) (x : K) :
    (H0 b+x • H1 b).det=(H0 (flip b)+x • H1 (flip b)).det := by
  have h := Hpoly_pencil_det b 1 x
  have hf := Hpoly_pencil_det (flip b) 1 x
  simp only [one_smul] at h hf
  rw [h,hf]
  simp [evenPencilProduct,flip,k]
  ring


end Brent.Paper2.Nonlinear.PhysicalSource
