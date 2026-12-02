import Brent.Paper2.Nonlinear.ShiftedEvenPencilDeterminant

/-! Flip invariance of the complete homogeneous donor determinant, proved
from the original physical diagonal coefficients over characteristic zero. -/
namespace Brent.Paper2.Nonlinear.DonorEvenPencilDeterminant
open PhysicalSource DonorPolynomial DonorReferenceMinors WeightedDiagonalDeterminant
open EvenPencilMinors
variable {K : Type*} [Field K] [CharZero K]
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def weights (b : Base K) : Fin 4 → K := DonorReferenceDeterminant.referenceWeights b

def diagonal (b : Base K) (x y : K) : Fin 4 → K :=
  ![-b.A*b.w*(b.A-b.T)*f b*x+(b.T+1)*(b.w+b.z)*W b*y,
    -b.A*b.w*(b.T+1)*x+(b.A-b.T)*(b.w+b.z)*y,
    b.A*b.z*((b.T+1)^2*b.w*(b.z+2)-4*b.T)*x -
      b.z*(b.A-b.T)*(b.T+1)*(b.w+b.z)*(b.z+2)*y,
    b.A*b.w*b.z*(b.A-b.T)*(b.T+1)*(b.z+2)*x-b.z*L b*y]

def reducedPencil (b : Base K) (x y : K) : M4 (K := K) :=
  shifted (pencil b x y) (weights b) (fun i => mixing b*diagonal b x y i)

theorem weights_eq_homogeneous (b : Base K) :
    weights b = HomogeneousGraphParity.donorWeight b.A (b.A-b.T) (b.T+1) (4*b.T) b.z b.w := by
  ext i
  fin_cases i <;>
    dsimp [weights, DonorReferenceDeterminant.referenceWeights,
      HomogeneousGraphParity.donorWeight, HomogeneousGraphParity.graph,
      HomogeneousGraphParity.base, HomogeneousGraphParity.scale, G, G0, k] <;> ring

theorem diagonal_eq_homogeneous (b : Base K) (x y : K) :
    diagonal b x y =
      HomogeneousGraphParity.donorGraph b.A (b.A-b.T) (b.T+1) (4*b.T) b.z b.w x y := by
  ext i
  fin_cases i <;>
    dsimp [diagonal, HomogeneousGraphParity.donorGraph, HomogeneousGraphParity.base,
      HomogeneousGraphParity.reflected, HomogeneousGraphParity.lower, f, W, L] <;> ring

theorem linear_coefficient_zero (b : Base K) (x y : K) :
    DonorReferenceDeterminant.linearCoefficient b (weights b) (diagonal b x y) = 0 := by
  rw [ShiftedEvenPencilDeterminant.linear_coefficient_eq_quadric,
    weights_eq_homogeneous, diagonal_eq_homogeneous]
  exact HomogeneousGraphParity.donor_quadric ..

theorem constant_coefficient_zero (b : Base K) (x y : K) :
    ShiftedEvenPencilDeterminant.constantCoefficient b x y (weights b) (diagonal b x y) = 0 := by
  rw [ShiftedEvenPencilDeterminant.constant_coefficient_eq_cubic,
    weights_eq_homogeneous, diagonal_eq_homogeneous,
    HomogeneousGraphParity.donor_cubic, HomogeneousGraphParity.donor_quadric]
  ring

theorem reduced_det_flip (b : Base K) (x y : K) :
    (reducedPencil b x y).det = (reducedPencil (flip b) x y).det := by
  have h := ShiftedEvenPencilDeterminant.shifted_difference b x y (weights b) (diagonal b x y)
  rw [linear_coefficient_zero, constant_coefficient_zero] at h
  simp only [mul_zero, add_zero] at h
  apply sub_eq_zero.mp
  simpa only [reducedPencil, DonorReferenceDeterminant.mixing_flip,
    show weights (flip b) = weights b from rfl,
    show diagonal (flip b) x y = diagonal b x y from rfl] using h

theorem pencil_factor (b : Base K) (x y : K) :
    x • P b 0+y • P b 1 = (b.z+1) • reducedPencil b x y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P, rowWeight, smallH, graphPoly, reducedPencil, shifted, pencil,
      weights, DonorReferenceDeterminant.referenceWeights, diagonal, mixing,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] <;> ring

/-- The original two donor determinant polynomials agree for every
physical base and every homogeneous pencil coordinate. -/
theorem pencil_det_flip (b : Base K) (x y : K) :
    (x • P b 0+y • P b 1).det = (x • P (flip b) 0+y • P (flip b) 1).det := by
  rw [pencil_factor, pencil_factor, Matrix.det_smul, Matrix.det_smul,
    Fintype.card_fin, reduced_det_flip]
  rfl

end Brent.Paper2.Nonlinear.DonorEvenPencilDeterminant
