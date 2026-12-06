import Brent.Paper2.Nonlinear.ShiftedEvenPencilDeterminant
import Brent.Paper2.Nonlinear.ReceiverEvenPencilData

/-! Exact determinant symmetry of the original reduced receiving pencil.
All source and graph variables are retained, including the homogeneous coordinates. -/
namespace Brent.Paper2.Nonlinear.ReceiverEvenPencilDeterminant
open PhysicalSource DonorPolynomial DonorReferenceMinors WeightedDiagonalDeterminant
open EvenPencilMinors SourceEvenDet
variable {K : Type*} [Field K] [CharZero K]
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def diagonal (b : Base K) (x y : K) : Fin 4 → K :=
  ![(b.w+b.z)*(b.z+2)*(b.A-b.T)*x+(b.T+1)*(b.z+2)*b.w*y,
    -(b.T+1)*(b.w+b.z)*(b.z+2)*b.A*W b*x-f b*(b.z+2)*b.w*b.A*(b.A-b.T)*y,
    L b*x+(b.T+1)*(b.z+2)*b.w*(b.A-b.T)*y,
    -(b.T+1)*(b.w+b.z)*(b.z+2)*b.A*(b.A-b.T)*x -
      b.A*((b.T+1)^2*b.w*(b.z+2)-4*b.T)*y]

def reducedPencil (b : Base K) (x y : K) : M4 (K := K) :=
  shifted (pencil b x y) (recvWeight b) (fun i => mixing b*diagonal b x y i)

theorem weights_eq_homogeneous (b : Base K) :
    recvWeight b =
      HomogeneousGraphParity.receiverWeight b.A (b.A-b.T) (b.T+1) (4*b.T) b.z b.w := by
  ext i
  fin_cases i <;>
    dsimp [recvWeight, HomogeneousGraphParity.receiverWeight,
      HomogeneousGraphParity.graph, HomogeneousGraphParity.base,
      HomogeneousGraphParity.scale, G, G0, k] <;> ring

theorem diagonal_eq_homogeneous (b : Base K) (x y : K) :
    diagonal b x y =
      HomogeneousGraphParity.receiverGraph b.A (b.A-b.T) (b.T+1) (4*b.T) b.z b.w x y := by
  ext i
  fin_cases i <;>
    dsimp [diagonal, HomogeneousGraphParity.receiverGraph, HomogeneousGraphParity.base,
      HomogeneousGraphParity.reflected, HomogeneousGraphParity.lower, f, W, L] <;> ring

theorem linear_coefficient_zero (b : Base K) (x y : K) :
    DonorReferenceDeterminant.linearCoefficient b (recvWeight b) (diagonal b x y) = 0 := by
  rw [ShiftedEvenPencilDeterminant.linear_coefficient_eq_quadric,
    weights_eq_homogeneous, diagonal_eq_homogeneous]
  exact HomogeneousGraphParity.receiver_quadric ..

theorem constant_coefficient_zero (b : Base K) (x y : K) :
    ShiftedEvenPencilDeterminant.constantCoefficient b x y (recvWeight b) (diagonal b x y) = 0 := by
  rw [ShiftedEvenPencilDeterminant.constant_coefficient_eq_cubic,
    weights_eq_homogeneous, diagonal_eq_homogeneous,
    HomogeneousGraphParity.receiver_cubic, HomogeneousGraphParity.receiver_quadric]
  ring

theorem reduced_det_flip (b : Base K) (x y : K) :
    (reducedPencil b x y).det = (reducedPencil (flip b) x y).det := by
  have h := ShiftedEvenPencilDeterminant.shifted_difference b x y (recvWeight b) (diagonal b x y)
  rw [linear_coefficient_zero, constant_coefficient_zero] at h
  simp only [mul_zero, add_zero] at h
  apply sub_eq_zero.mp
  simpa only [reducedPencil, DonorReferenceDeterminant.mixing_flip,
    show recvWeight (flip b) = recvWeight b from rfl,
    show diagonal (flip b) x y = diagonal b x y from rfl] using h

theorem pencil_factor (b : Base K) (x y : K) :
    x • recvP b 0+y • recvP b 1 = reducedPencil b x y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [recvP, recvWeight, recvGraph, smallH, reducedPencil, shifted, pencil,
      diagonal, mixing, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] <;> ring

/-- The complete two receiving determinant polynomials coincide without
adding an open-domain hypothesis or specializing the physical parameters. -/
theorem pencil_det_flip (b : Base K) (x y : K) :
    (x • recvP b 0+y • recvP b 1).det =
      (x • recvP (flip b) 0+y • recvP (flip b) 1).det := by
  rw [pencil_factor, pencil_factor, reduced_det_flip]

end Brent.Paper2.Nonlinear.ReceiverEvenPencilDeterminant
