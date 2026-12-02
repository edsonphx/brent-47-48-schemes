import Brent.Paper2.Nonlinear.ReducedEvenPencil
import Brent.Paper2.Nonlinear.EvenPencilFrame

/-! Small principal-minor certificates for the original even pencil.
The scalar frame and graph factors are separated before forming a determinant. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Brent.Paper2.Nonlinear.EvenPencilParity
open PhysicalSource DonorPolynomial
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]

def frameScale (b : Base K) : K := (b.s+b.r)*(b.s*b.r+1)
def firstAxis (A T x y : K) : K := (A-T)*x+(T+1)*y
def secondAxis (A T x y : K) : K := A*(T+1)*x-(A-T)*y
def axisPolar (A T x y : K) : K := x*secondAxis A T x y-y*firstAxis A T x y
def axisScale (A T : K) : K := (A+1)*(A+T^2)
def frameCorrection (b : Base K) (x y : K) : K :=
  b.r*(b.s*b.r+1)*(b.A+1)*(b.T*x-y)*(b.A*x+b.T*y)+
    (b.s+b.r)*axisScale b.A b.T*(x-y)*(b.A*x+y)

def sourcePencil (b : Base K) (x y : K) : M4 (K := K) :=
  x • smallH0 b+y • smallH1 b

def principalTriple (M : M4 (K := K)) (i : Fin 4) : K :=
  SmallDet.det3 (M.submatrix i.succAbove i.succAbove)

def sourceFrame (b : Base K) : EvenPencilFrame.Data K where
  p := b.r*(b.s-1)
  q := b.r+1
  t := b.s*(b.r+1)
  v := b.s-1
  r := b.r
  s := b.s
  a := b.A*b.s+b.T
  b := b.A+b.T*b.s
  c := b.s*(b.T*b.r+1)
  d := b.A*(b.T+b.r)
  scale := axisScale b.A b.T

theorem sourcePencil_frame (b : Base K) (x y : K) :
    sourcePencil b x y = EvenPencilFrame.matrix (sourceFrame b) x y
      (firstAxis b.A b.T x y) (secondAxis b.A b.T x y) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sourcePencil, smallH0, smallH1, EvenPencilFrame.matrix, sourceFrame,
      firstAxis, secondAxis, axisScale, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul] <;> ring

theorem sourceFrame_volume (b : Base K) :
    EvenPencilFrame.volume (sourceFrame b) = frameScale b := by
  dsimp [EvenPencilFrame.volume, sourceFrame, frameScale]
  ring

theorem sourceFrame_energy (b : Base K) :
    EvenPencilFrame.energy (sourceFrame b) = b.A*b.T*frameScale b := by
  dsimp [EvenPencilFrame.energy, sourceFrame, frameScale, axisScale]
  ring

theorem pair_factor_zero_one (b : Base K) (x y : K) :
    SmallDet.principal2 (sourcePencil b x y) 0 1 =
      4*frameScale b*(b.A*b.T*frameScale b+b.r*b.s*axisScale b.A b.T)*x*y := by
  calc
    _ = 4*EvenPencilFrame.volume (sourceFrame b)*
        (EvenPencilFrame.energy (sourceFrame b)+(sourceFrame b).r*
          (sourceFrame b).s*(sourceFrame b).scale)*x*y := by
      rw [sourcePencil_frame]
      exact EvenPencilFrame.pair_zero_one _ _ _ _ _
    _ = _ := by rw [sourceFrame_volume, sourceFrame_energy]; rfl

theorem pair_factor_two_three (b : Base K) (x y : K) :
    SmallDet.principal2 (sourcePencil b x y) 2 3 =
      4*frameScale b*(b.A*b.T*frameScale b+b.r*b.s*axisScale b.A b.T)*
        firstAxis b.A b.T x y*secondAxis b.A b.T x y := by
  calc
    _ = 4*EvenPencilFrame.volume (sourceFrame b)*
        (EvenPencilFrame.energy (sourceFrame b)+(sourceFrame b).r*
          (sourceFrame b).s*(sourceFrame b).scale)*
        firstAxis b.A b.T x y*secondAxis b.A b.T x y := by
      rw [sourcePencil_frame]
      exact EvenPencilFrame.pair_two_three _ _ _ _ _
    _ = _ := by rw [sourceFrame_volume, sourceFrame_energy]; rfl

theorem triple_factor_zero (b : Base K) (x y : K) :
    principalTriple (sourcePencil b x y) 0 =
      4*b.A*b.T*(frameScale b)^2*firstAxis b.A b.T x y*
        secondAxis b.A b.T x y*sourcePencil b x y 1 1 := by
  calc
    _ = 4*EvenPencilFrame.volume (sourceFrame b)*EvenPencilFrame.energy (sourceFrame b)*
        firstAxis b.A b.T x y*secondAxis b.A b.T x y*sourcePencil b x y 1 1 := by
      rw [sourcePencil_frame]
      exact EvenPencilFrame.principal_zero _ _ _ _ _
    _ = _ := by rw [sourceFrame_volume, sourceFrame_energy]; ring

theorem triple_factor_one (b : Base K) (x y : K) :
    principalTriple (sourcePencil b x y) 1 =
      4*b.A*b.T*(frameScale b)^2*firstAxis b.A b.T x y*
        secondAxis b.A b.T x y*sourcePencil b x y 0 0 := by
  calc
    _ = 4*EvenPencilFrame.volume (sourceFrame b)*EvenPencilFrame.energy (sourceFrame b)*
        firstAxis b.A b.T x y*secondAxis b.A b.T x y*sourcePencil b x y 0 0 := by
      rw [sourcePencil_frame]
      exact EvenPencilFrame.principal_one _ _ _ _ _
    _ = _ := by rw [sourceFrame_volume, sourceFrame_energy]; ring

theorem triple_factor_two (b : Base K) (x y : K) :
    principalTriple (sourcePencil b x y) 2 =
      4*b.A*b.T*(frameScale b)^2*x*y*sourcePencil b x y 3 3 := by
  calc
    _ = 4*EvenPencilFrame.volume (sourceFrame b)*EvenPencilFrame.energy (sourceFrame b)*
        x*y*sourcePencil b x y 3 3 := by
      rw [sourcePencil_frame]
      exact EvenPencilFrame.principal_two _ _ _ _ _
    _ = _ := by rw [sourceFrame_volume, sourceFrame_energy]; ring

theorem triple_factor_three (b : Base K) (x y : K) :
    principalTriple (sourcePencil b x y) 3 =
      4*b.A*b.T*(frameScale b)^2*x*y*sourcePencil b x y 2 2 := by
  calc
    _ = 4*EvenPencilFrame.volume (sourceFrame b)*EvenPencilFrame.energy (sourceFrame b)*
        x*y*sourcePencil b x y 2 2 := by
      rw [sourcePencil_frame]
      exact EvenPencilFrame.principal_three _ _ _ _ _
    _ = _ := by rw [sourceFrame_volume, sourceFrame_energy]; ring

theorem principalTriple_zero (M : M4 (K := K)) :
    principalTriple M 0 =
      M 1 1*M 2 2*M 3 3-M 1 1*M 2 3*M 3 2-
      M 1 2*M 2 1*M 3 3+M 1 2*M 2 3*M 3 1+
      M 1 3*M 2 1*M 3 2-M 1 3*M 2 2*M 3 1 := rfl

theorem principalTriple_one (M : M4 (K := K)) :
    principalTriple M 1 =
      M 0 0*M 2 2*M 3 3-M 0 0*M 2 3*M 3 2-
      M 0 2*M 2 0*M 3 3+M 0 2*M 2 3*M 3 0+
      M 0 3*M 2 0*M 3 2-M 0 3*M 2 2*M 3 0 := rfl

theorem principalTriple_two (M : M4 (K := K)) :
    principalTriple M 2 =
      M 0 0*M 1 1*M 3 3-M 0 0*M 1 3*M 3 1-
      M 0 1*M 1 0*M 3 3+M 0 1*M 1 3*M 3 0+
      M 0 3*M 1 0*M 3 1-M 0 3*M 1 1*M 3 0 := rfl

theorem principalTriple_three (M : M4 (K := K)) :
    principalTriple M 3 =
      M 0 0*M 1 1*M 2 2-M 0 0*M 1 2*M 2 1-
      M 0 1*M 1 0*M 2 2+M 0 1*M 1 2*M 2 0+
      M 0 2*M 1 0*M 2 1-M 0 2*M 1 1*M 2 0 := rfl

theorem frameScale_flip (b : Base K) : frameScale (PhysicalSource.flip b)= -frameScale b := by
  simp [frameScale,PhysicalSource.flip] <;> ring

theorem sourcePencil_det (b : Base K) (x y : K) :
    (sourcePencil b x y).det =
      16*b.A^2*b.T^2*(frameScale b)^4*x*y*
        firstAxis b.A b.T x y*secondAxis b.A b.T x y := by
  rw [sourcePencil,reduced_even_factor,Matrix.det_mul,Matrix.det_mul,
    evenRowDirections_det,evenPencilCore_det]
  simp [Matrix.det_diagonal,Fin.prod_univ_four,frameScale,firstAxis,secondAxis]
  ring

theorem sourcePencil_det_flip (b : Base K) (x y : K) :
    (sourcePencil (PhysicalSource.flip b) x y).det=(sourcePencil b x y).det := by
  rw [sourcePencil_det,sourcePencil_det,frameScale_flip]
  simp only [PhysicalSource.flip]
  ring

theorem diagonal_sum (b : Base K) (x y : K) (i : Fin 4) :
    sourcePencil b x y i i+sourcePencil (PhysicalSource.flip b) x y i i =
      -4*b.r*b.s*(![firstAxis b.A b.T x y,secondAxis b.A b.T x y,
        axisScale b.A b.T*x,axisScale b.A b.T*y] : Fin 4 → K) i := by
  fin_cases i <;> simp [sourcePencil,smallH0,smallH1,PhysicalSource.flip,
    firstAxis,secondAxis,axisScale,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] <;> ring

theorem triple_sum_zero (b : Base K) (x y : K) :
    principalTriple (sourcePencil b x y) 0+
      principalTriple (sourcePencil (PhysicalSource.flip b) x y) 0 =
    -16*b.r*b.s*b.A*b.T*(frameScale b)^2*
      firstAxis b.A b.T x y*(secondAxis b.A b.T x y)^2 := by
  rw [triple_factor_zero, triple_factor_zero, frameScale_flip]
  calc
    _ = 4*b.A*b.T*(frameScale b)^2*firstAxis b.A b.T x y*
        secondAxis b.A b.T x y*
        (sourcePencil b x y 1 1+sourcePencil (PhysicalSource.flip b) x y 1 1) := by
      dsimp only [PhysicalSource.flip]
      ring
    _ = _ := by rw [diagonal_sum]; change _*(-4*b.r*b.s*secondAxis b.A b.T x y) = _; ring

theorem triple_sum_one (b : Base K) (x y : K) :
    principalTriple (sourcePencil b x y) 1+
      principalTriple (sourcePencil (PhysicalSource.flip b) x y) 1 =
    -16*b.r*b.s*b.A*b.T*(frameScale b)^2*
      (firstAxis b.A b.T x y)^2*secondAxis b.A b.T x y := by
  rw [triple_factor_one, triple_factor_one, frameScale_flip]
  calc
    _ = 4*b.A*b.T*(frameScale b)^2*firstAxis b.A b.T x y*
        secondAxis b.A b.T x y*
        (sourcePencil b x y 0 0+sourcePencil (PhysicalSource.flip b) x y 0 0) := by
      dsimp only [PhysicalSource.flip]
      ring
    _ = _ := by rw [diagonal_sum]; change _*(-4*b.r*b.s*firstAxis b.A b.T x y) = _; ring

theorem triple_sum_two (b : Base K) (x y : K) :
    principalTriple (sourcePencil b x y) 2+
      principalTriple (sourcePencil (PhysicalSource.flip b) x y) 2 =
    -16*b.r*b.s*b.A*b.T*(frameScale b)^2*axisScale b.A b.T*x*y^2 := by
  rw [triple_factor_two, triple_factor_two, frameScale_flip]
  calc
    _ = 4*b.A*b.T*(frameScale b)^2*x*y*
        (sourcePencil b x y 3 3+sourcePencil (PhysicalSource.flip b) x y 3 3) := by
      dsimp only [PhysicalSource.flip]
      ring
    _ = _ := by rw [diagonal_sum]; change _*(-4*b.r*b.s*(axisScale b.A b.T*y)) = _; ring

theorem triple_sum_three (b : Base K) (x y : K) :
    principalTriple (sourcePencil b x y) 3+
      principalTriple (sourcePencil (PhysicalSource.flip b) x y) 3 =
    -16*b.r*b.s*b.A*b.T*(frameScale b)^2*axisScale b.A b.T*x^2*y := by
  rw [triple_factor_three, triple_factor_three, frameScale_flip]
  calc
    _ = 4*b.A*b.T*(frameScale b)^2*x*y*
        (sourcePencil b x y 2 2+sourcePencil (PhysicalSource.flip b) x y 2 2) := by
      dsimp only [PhysicalSource.flip]
      ring
    _ = _ := by rw [diagonal_sum]; change _*(-4*b.r*b.s*(axisScale b.A b.T*x)) = _; ring

theorem pair_difference_zero_one (b : Base K) (x y : K) :
    SmallDet.principal2 (sourcePencil b x y) 0 1-
      SmallDet.principal2 (sourcePencil (PhysicalSource.flip b) x y) 0 1 =
    8*b.r*b.s*frameScale b*axisScale b.A b.T*x*y := by
  rw [pair_factor_zero_one, pair_factor_zero_one, frameScale_flip]
  dsimp only [PhysicalSource.flip]
  ring

theorem pair_difference_zero_two (b : Base K) (x y : K) :
    SmallDet.principal2 (sourcePencil b x y) 0 2-
      SmallDet.principal2 (sourcePencil (PhysicalSource.flip b) x y) 0 2 =
    8*b.r*b.s*(b.T+1)*(frameScale b*
      (-b.T*axisPolar b.A b.T x y+axisScale b.A b.T*x*y)+frameCorrection b x y) := by
  dsimp [SmallDet.principal2,sourcePencil,smallH0,smallH1,PhysicalSource.flip,frameScale,
    frameCorrection,firstAxis,secondAxis,axisPolar,axisScale,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem pair_difference_zero_three (b : Base K) (x y : K) :
    SmallDet.principal2 (sourcePencil b x y) 0 3-
      SmallDet.principal2 (sourcePencil (PhysicalSource.flip b) x y) 0 3 =
    8*b.r*b.s*(b.A-b.T)*(frameScale b*b.A*axisPolar b.A b.T x y-frameCorrection b x y) := by
  dsimp [SmallDet.principal2,sourcePencil,smallH0,smallH1,PhysicalSource.flip,frameScale,
    frameCorrection,firstAxis,secondAxis,axisPolar,axisScale,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem pair_difference_one_two (b : Base K) (x y : K) :
    SmallDet.principal2 (sourcePencil b x y) 1 2-
      SmallDet.principal2 (sourcePencil (PhysicalSource.flip b) x y) 1 2 =
    8*b.r*b.s*(b.A-b.T)*(frameScale b*b.T*axisPolar b.A b.T x y-frameCorrection b x y) := by
  dsimp [SmallDet.principal2,sourcePencil,smallH0,smallH1,PhysicalSource.flip,frameScale,
    frameCorrection,firstAxis,secondAxis,axisPolar,axisScale,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem pair_difference_one_three (b : Base K) (x y : K) :
    SmallDet.principal2 (sourcePencil b x y) 1 3-
      SmallDet.principal2 (sourcePencil (PhysicalSource.flip b) x y) 1 3 =
    8*b.r*b.s*b.A*(b.T+1)*(frameScale b*
      (b.A*axisPolar b.A b.T x y+axisScale b.A b.T*x*y)-frameCorrection b x y) := by
  dsimp [SmallDet.principal2,sourcePencil,smallH0,smallH1,PhysicalSource.flip,frameScale,
    frameCorrection,firstAxis,secondAxis,axisPolar,axisScale,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem pair_difference_two_three (b : Base K) (x y : K) :
    SmallDet.principal2 (sourcePencil b x y) 2 3-
      SmallDet.principal2 (sourcePencil (PhysicalSource.flip b) x y) 2 3 =
    8*b.r*b.s*frameScale b*axisScale b.A b.T*
      firstAxis b.A b.T x y*secondAxis b.A b.T x y := by
  rw [pair_factor_two_three, pair_factor_two_three, frameScale_flip]
  dsimp only [PhysicalSource.flip]
  ring

end Brent.Paper2.Nonlinear.EvenPencilParity
