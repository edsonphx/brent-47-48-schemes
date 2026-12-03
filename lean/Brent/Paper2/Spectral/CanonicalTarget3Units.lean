import Brent.Paper2.Spectral.CanonicalTarget3Data
namespace Brent.Paper2.Spectral.CanonicalTargets.Compact3
open Nonlinear.PhysicalSource (H0 H1 Hpoly flip flipT oddSign columnSign)
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]
set_option Elab.async false

theorem determinant_factor (A T s r : K) :
    Nonlinear.SmallDet.det4 (gradeBlock (target A T s r 3 0) 0) =
      D A T s r * (A*s*(A+1)*(A+T^2)^2/8) := by
  simp [D,gradeBlock,target,alternate,allSlices,colOrder,E,H,Hpoly,H0,H1,base,
    Nonlinear.PhysicalSource.flip,flipT,oddSign,columnSign,Matrix.sub_apply,
    Nonlinear.SmallDet.det4,Nonlinear.SmallDet.det3,
    Matrix.submatrix_apply,Fin.sum_univ_four,Fin.ofNat,Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

theorem D_ne_zero (A T s r : K) (hu : unitOpen A T s r 3) : D A T s r ≠ 0 := by
  intro hD
  have h := hu 0
  rw [determinant_factor, hD, zero_mul] at h
  exact h rfl

end Brent.Paper2.Spectral.CanonicalTargets.Compact3
