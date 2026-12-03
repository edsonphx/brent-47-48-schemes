import Brent.Paper2.Spectral.CanonicalTargets

namespace Brent.Paper2.Spectral.CanonicalTargets
open scoped BigOperators
open Nonlinear.PhysicalSource (Hpoly H0 H1 flip)
variable {K : Type*} [Field K] [CharZero K]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem commutation2 (A T s r : K) (hu : unitOpen A T s r 2)
    (i j : Fin 3) :
    Commute (normalized A T s r 2 i) (normalized A T s r 2 j) := by
  have h0 := hu 0
  have h1 := hu 1
  have increasing (i j : Fin 3) (hij : i < j) :
      Commute (normalized A T s r 2 i) (normalized A T s r 2 j) := by
    show normalized A T s r 2 i*normalized A T s r 2 j=
      normalized A T s r 2 j*normalized A T s r 2 i
    fin_cases i <;> fin_cases j <;> norm_num at hij
    all_goals
      ext x y
      fin_cases x <;> fin_cases y <;>
        simp [normalized,Matrix.mul_apply,Fin.sum_univ_succ,evenInverse,
          inverseBlock,Matrix.smul_apply,smul_eq_mul,Fin.ofNat] <;>
        field_simp [h0,h1] <;>
        simp [normalized,baseWord,extraWord,evenInverse,inverseBlock,gradeBlock,target,alternate,allSlices,colOrder,E,H,base,flip,Hpoly,H0,H1,Nonlinear.PhysicalSource.flipT,Nonlinear.PhysicalSource.oddSign,Nonlinear.PhysicalSource.columnSign,Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_succ,Fin.ofNat,Matrix.one_apply,adj4,Nonlinear.SmallDet.det4,Nonlinear.SmallDet.det3,Matrix.submatrix_apply,Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact increasing i j hij
  · exact Commute.refl _
  · exact (increasing j i hji).symm

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem words2 (A T s r : K) (hu : unitOpen A T s r 2) (j : Fin 3) :
    denom A T s r 2 • extraWord A T s r 2 j=
      ∑ i : Fin 3,relation A T s r 2 i j • baseWord A T s r 2 i := by
  have h0 := hu 0
  have h1 := hu 1
  ext x y
  fin_cases j <;> fin_cases x <;> fin_cases y <;>
    simp [baseWord,extraWord,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
      Fin.sum_univ_succ,denom,relation,normalized,Matrix.mul_apply,evenInverse,
      inverseBlock,Fin.ofNat] <;>
    field_simp [h0,h1] <;>
    simp [normalized,baseWord,extraWord,evenInverse,inverseBlock,gradeBlock,target,alternate,allSlices,colOrder,E,H,base,flip,Hpoly,H0,H1,Nonlinear.PhysicalSource.flipT,Nonlinear.PhysicalSource.oddSign,Nonlinear.PhysicalSource.columnSign,Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_succ,Fin.ofNat,Matrix.one_apply,adj4,Nonlinear.SmallDet.det4,Nonlinear.SmallDet.det3,Matrix.submatrix_apply,Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem trace2 (A T s r : K) (hu : unitOpen A T s r 2) :
    (normalized A T s r 2 0*grading).trace=0 := by
  have h0 := hu 0
  have h1 := hu 1
  simp [Matrix.trace,grading,Matrix.mul_diagonal,normalized,Matrix.mul_apply,
    Fin.sum_univ_succ,evenInverse,inverseBlock,Matrix.smul_apply,smul_eq_mul,Fin.ofNat] <;>
    field_simp [h0,h1] <;>
    simp [normalized,baseWord,extraWord,evenInverse,inverseBlock,gradeBlock,target,alternate,allSlices,colOrder,E,H,base,flip,Hpoly,H0,H1,Nonlinear.PhysicalSource.flipT,Nonlinear.PhysicalSource.oddSign,Nonlinear.PhysicalSource.columnSign,Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_succ,Fin.ofNat,Matrix.one_apply,adj4,Nonlinear.SmallDet.det4,Nonlinear.SmallDet.det3,Matrix.submatrix_apply,Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

end Brent.Paper2.Spectral.CanonicalTargets
