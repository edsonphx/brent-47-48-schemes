import Brent.Paper2.Nonlinear.DonorReferenceMinors
import Brent.Paper2.Nonlinear.EvenPencilPrincipalMinors

/-! Principal-minor certificates for the full original even source pencil.
The source variables and both homogeneous pencil coordinates remain independent. -/
namespace Brent.Paper2.Nonlinear.EvenPencilMinors
open PhysicalSource DonorPolynomial DonorReferenceMinors WeightedDiagonalDeterminant
variable {K : Type*} [Field K] [CharZero K]
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def pencil (b : Base K) (x y : K) : M4 (K := K) :=
  x • smallH0 b + y • smallH1 b

def firstDirection (b : Base K) (x y : K) : K :=
  (b.A-b.T)*x+(b.T+1)*y

def secondDirection (b : Base K) (x y : K) : K :=
  b.A*(b.T+1)*x-(b.A-b.T)*y

def mixedParameter (b : Base K) : K :=
  2*b.A*(b.T+1)*b.s +
  (-b.A^2+b.A*b.T^2+2*b.A*b.T+b.A+b.T^2)*b.r +
  2*b.A*b.T*(b.T+1)*b.r^2*b.s +
  (b.A^2+b.A*b.T^2+2*b.A*b.T+b.A-b.T^2)*b.r*b.s^2

def sourceParameter (b : Base K) (x y : K) : K :=
  (b.A*x^2-y^2)*firstParameter b+x*y*mixedParameter b

def diagonalSum (b : Base K) (x y : K) : Fin 4 → K :=
  ![-4*b.r*b.s*firstDirection b x y,-4*b.r*b.s*secondDirection b x y,
    -4*b.r*b.s*(b.A+1)*k b*x,-4*b.r*b.s*(b.A+1)*k b*y]

theorem diagonal_sum (b : Base K) (x y : K) (i : Fin 4) :
    pencil b x y i i+pencil (flip b) x y i i = diagonalSum b x y i := by
  fin_cases i <;>
    simp [pencil, smallH0, smallH1, PhysicalSource.flip, diagonalSum,
      firstDirection, secondDirection, k, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] <;> ring

theorem minor_pair_zero_one (b : Base K) (x y : K) :
    SmallDet.principal2 (pencil b x y) 0 1 -
      SmallDet.principal2 (pencil (flip b) x y) 0 1 =
      8*b.r*b.s*(b.A+1)*k b*x*y*mixing b := by
  simp [SmallDet.principal2, pencil, smallH0, smallH1, PhysicalSource.flip,
    k, mixing, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] <;> ring

theorem minor_pair_zero_two (b : Base K) (x y : K) :
    SmallDet.principal2 (pencil b x y) 0 2 -
      SmallDet.principal2 (pencil (flip b) x y) 0 2 =
      8*b.r*b.s*(b.T+1)*sourceParameter b x y := by
  simp [SmallDet.principal2, pencil, smallH0, smallH1, PhysicalSource.flip,
    sourceParameter, firstParameter, mixedParameter,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] <;> ring

theorem minor_pair_zero_three (b : Base K) (x y : K) :
    SmallDet.principal2 (pencil b x y) 0 3 -
      SmallDet.principal2 (pencil (flip b) x y) 0 3 =
      8*b.r*b.s*(b.A-b.T)*(-sourceParameter b x y+
        firstDirection b x y*secondDirection b x y*mixing b) := by
  simp [SmallDet.principal2, pencil, smallH0, smallH1, PhysicalSource.flip,
    sourceParameter, firstParameter, mixedParameter, firstDirection, secondDirection,
    mixing, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] <;> ring

theorem minor_pair_one_two (b : Base K) (x y : K) :
    SmallDet.principal2 (pencil b x y) 1 2 -
      SmallDet.principal2 (pencil (flip b) x y) 1 2 =
      -8*b.r*b.s*(b.A-b.T)*(sourceParameter b x y-(b.A+1)*k b*x*y*mixing b) := by
  simp [SmallDet.principal2, pencil, smallH0, smallH1, PhysicalSource.flip,
    sourceParameter, firstParameter, mixedParameter, k, mixing,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] <;> ring

theorem minor_pair_one_three (b : Base K) (x y : K) :
    SmallDet.principal2 (pencil b x y) 1 3 -
      SmallDet.principal2 (pencil (flip b) x y) 1 3 =
      8*b.A*b.r*b.s*(b.T+1)*(-sourceParameter b x y+
        (firstDirection b x y*secondDirection b x y+(b.A+1)*k b*x*y)*mixing b) := by
  simp [SmallDet.principal2, pencil, smallH0, smallH1, PhysicalSource.flip,
    sourceParameter, firstParameter, mixedParameter, firstDirection, secondDirection,
    k, mixing, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] <;> ring

theorem minor_pair_two_three (b : Base K) (x y : K) :
    SmallDet.principal2 (pencil b x y) 2 3 -
      SmallDet.principal2 (pencil (flip b) x y) 2 3 =
      8*b.r*b.s*(b.A+1)*k b*firstDirection b x y*secondDirection b x y*mixing b := by
  simp [SmallDet.principal2, pencil, smallH0, smallH1, PhysicalSource.flip,
    firstDirection, secondDirection, k, mixing,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] <;> ring

theorem minor_triple_omit_zero (b : Base K) (x y : K) :
    principal3 (pencil b x y) 0 + principal3 (pencil (flip b) x y) 0 =
      -16*b.A*b.T*b.r*b.s*firstDirection b x y*(secondDirection b x y)^2*(mixing b)^2 := by
  simpa only [principal3, EvenPencilParity.principalTriple, pencil,
    EvenPencilParity.sourcePencil, firstDirection, EvenPencilParity.firstAxis,
    secondDirection, EvenPencilParity.secondAxis, mixing, EvenPencilParity.frameScale,
    mul_assoc, mul_left_comm, mul_comm] using EvenPencilParity.triple_sum_zero b x y

theorem minor_triple_omit_one (b : Base K) (x y : K) :
    principal3 (pencil b x y) 1 + principal3 (pencil (flip b) x y) 1 =
      -16*b.A*b.T*b.r*b.s*(firstDirection b x y)^2*secondDirection b x y*(mixing b)^2 := by
  simpa only [principal3, EvenPencilParity.principalTriple, pencil,
    EvenPencilParity.sourcePencil, firstDirection, EvenPencilParity.firstAxis,
    secondDirection, EvenPencilParity.secondAxis, mixing, EvenPencilParity.frameScale,
    mul_assoc, mul_left_comm, mul_comm] using EvenPencilParity.triple_sum_one b x y

theorem minor_triple_omit_two (b : Base K) (x y : K) :
    principal3 (pencil b x y) 2 + principal3 (pencil (flip b) x y) 2 =
      -16*b.A*b.T*b.r*b.s*(b.A+1)*k b*x*y^2*(mixing b)^2 := by
  simpa only [principal3, EvenPencilParity.principalTriple, pencil,
    EvenPencilParity.sourcePencil, mixing, EvenPencilParity.frameScale,
    EvenPencilParity.axisScale, k,
    mul_assoc, mul_left_comm, mul_comm] using EvenPencilParity.triple_sum_two b x y

theorem minor_triple_omit_three (b : Base K) (x y : K) :
    principal3 (pencil b x y) 3 + principal3 (pencil (flip b) x y) 3 =
      -16*b.A*b.T*b.r*b.s*(b.A+1)*k b*x^2*y*(mixing b)^2 := by
  simpa only [principal3, EvenPencilParity.principalTriple, pencil,
    EvenPencilParity.sourcePencil, mixing, EvenPencilParity.frameScale,
    EvenPencilParity.axisScale, k,
    mul_assoc, mul_left_comm, mul_comm] using EvenPencilParity.triple_sum_three b x y

theorem pencil_det (b : Base K) (x y : K) :
    (pencil b x y).det =
      16*b.A^2*b.T^2*(mixing b)^4*x*y*firstDirection b x y*secondDirection b x y := by
  rw [pencil, reduced_even_factor, Matrix.det_mul, Matrix.det_mul,
    evenRowDirections_det, Matrix.det_diagonal, evenPencilCore_det]
  simp [Fin.prod_univ_succ, mixing, firstDirection, secondDirection] <;> ring

theorem pencil_det_flip (b : Base K) (x y : K) :
    (pencil b x y).det = (pencil (flip b) x y).det := by
  rw [pencil_det, pencil_det]
  simp only [mixing, firstDirection, secondDirection, PhysicalSource.flip]
  ring

end Brent.Paper2.Nonlinear.EvenPencilMinors
