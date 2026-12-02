import Brent.Paper2.Nonlinear.EvenPencilFrame
import Brent.Paper2.Nonlinear.SmallDet

/-! The core determinant of the paired even pencil factors before any
physical source coordinates are substituted. No scalar is cancelled. -/
namespace Brent.Paper2.Nonlinear.EvenPencilFrame
variable {K : Type*} [CommRing K]
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The core after separating the two independent top row directions. -/
def core (f : Data K) (P Q : K) : Matrix (Fin 4) (Fin 4) K :=
  ![![2*f.a,2*f.d,-1,0],
    ![-2*f.c,2*f.r*f.b,0,f.r],
    ![4*f.p*f.s*f.scale*P,4*f.q*f.r*f.s*f.scale*Q,
      -2*f.p*f.b*P-2*f.q*f.c*Q,-2*f.p*f.d*P+2*f.q*f.r*f.a*Q],
    ![4*f.t*f.s*f.scale*P,-4*f.v*f.r*f.s*f.scale*Q,
      -2*f.t*f.b*P+2*f.v*f.c*Q,-2*f.t*f.d*P-2*f.v*f.r*f.a*Q]]

private def coreBasis (f : Data K) : Matrix (Fin 4) (Fin 4) K :=
  ![![2*f.a,2*f.d,-1,0],
    ![-2*f.c,2*f.r*f.b,0,f.r],
    ![4*f.s*f.scale,0,-2*f.b,-2*f.d],
    ![0,4*f.r*f.s*f.scale,-2*f.c,2*f.r*f.a]]

private def coreDirections (f : Data K) (P Q : K) : Matrix (Fin 4) (Fin 4) K :=
  ![![1,0,0,0],![0,1,0,0],![0,0,f.p*P,f.q*Q],![0,0,f.t*P,-f.v*Q]]

private theorem core_factor (f : Data K) (P Q : K) :
    core f P Q = coreDirections f P Q * coreBasis f := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [core,coreDirections,coreBasis,Matrix.mul_apply,Fin.sum_univ_four] <;> ring

private theorem coreBasis_det (f : Data K) :
    (coreBasis f).det = -16*(energy f)^2 := by
  rw [← SmallDet.det4_eq]
  simp [coreBasis,SmallDet.det4,SmallDet.det3,Matrix.submatrix_apply,
    Fin.sum_univ_four,Fin.succAbove,Fin.succ,Fin.castSucc]
  dsimp [energy]
  ring

private theorem coreDirections_det (f : Data K) (P Q : K) :
    (coreDirections f P Q).det = -volume f*P*Q := by
  rw [← SmallDet.det4_eq]
  simp [coreDirections,SmallDet.det4,SmallDet.det3,Matrix.submatrix_apply,
    Fin.sum_univ_four,Fin.succAbove,Fin.succ,Fin.castSucc]
  dsimp [volume]
  ring

/-- The determinant is linear in the frame volume and quadratic in its
energy, even when either scalar or either pencil direction is zero. -/
theorem core_det (f : Data K) (P Q : K) :
    (core f P Q).det = 16*volume f*(energy f)^2*P*Q := by
  rw [core_factor,Matrix.det_mul,coreDirections_det,coreBasis_det]
  ring

end Brent.Paper2.Nonlinear.EvenPencilFrame
