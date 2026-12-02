import Brent.Paper2.Nonlinear.DonorPolynomialData
import Brent.Paper2.Nonlinear.DonorReferenceMinors
import Mathlib.Tactic.LinearCombination

/-! The common reference determinant of the original reduced donor.
Principal minors separate the four source coordinates from the graph
coordinates before normalization. No open-domain assumption is needed. -/
namespace Brent.Paper2.Nonlinear.DonorReferenceDeterminant
open PhysicalSource DonorPolynomial DonorReferenceMinors WeightedDiagonalDeterminant
variable {K : Type*} [Field K] [CharZero K]
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def firstCombination (b : Base K) (w d : Fin 4 → K) : K :=
  (b.A-b.T)*d 0*w 1-(b.T+1)*d 1*w 0

def secondCombination (b : Base K) (w d : Fin 4 → K) : K :=
  b.A*(b.T+1)*d 0*w 1+(b.A-b.T)*d 1*w 0

def linearCoefficient (b : Base K) (w d : Fin 4 → K) : K :=
  d 3*w 2*firstCombination b w d+d 2*w 3*secondCombination b w d

def constantCoefficient (b : Base K) (w d : Fin 4 → K) : K :=
  4*b.A*b.T*(b.A-b.T)*(b.T+1)*w 2*w 3*firstCombination b w d -
    2*(b.A+1)*(b.A-b.T)*k b*(b.T+1)*d 0*d 1*w 2*w 3 -
    d 2*d 3*firstCombination b w d +
    (b.A+1)*k b*w 3*d 0*d 1*d 2 -
    2*(b.A-b.T)*(b.T+1)*d 2*w 3*secondCombination b w d

theorem shifted_difference (b : Base K) (w d : Fin 4 → K) :
    (shifted (smallH1 b) w (fun i => mixing b*d i)).det -
      (shifted (smallH1 (flip b)) w (fun i => -mixing b*d i)).det =
      4*b.r*b.s*(mixing b)^2*
        (2*firstParameter b*linearCoefficient b w d+
          mixing b*constantCoefficient b w d) := by
  rw [det_shifted, det_shifted, reference_det_zero, reference_det_zero]
  have hd0 := diagonal_sum b 0
  have hd1 := diagonal_sum b 1
  have hd2 := diagonal_sum b 2
  have hd3 := diagonal_sum b 3
  dsimp [diagonalSum] at hd0 hd1 hd2 hd3
  have hp01 := minor_pair_zero_one b
  have hp02 := minor_pair_zero_two b
  have hp03 := minor_pair_zero_three b
  have hp12 := minor_pair_one_two b
  have hp13 := minor_pair_one_three b
  have hp23 := minor_pair_two_three b
  simp only [secondParameter] at hp03 hp13
  dsimp [linearCoefficient, constantCoefficient, firstCombination, secondCombination]
  linear_combination
    -(mixing b*d 0*w 1*w 2*w 3) * minor_triple_omit_zero b -
    (mixing b*d 1*w 0*w 2*w 3) * minor_triple_omit_one b -
    (mixing b*d 2*w 0*w 1*w 3) * minor_triple_omit_two b -
    (mixing b*d 3*w 0*w 1*w 2) * minor_triple_omit_three b +
    ((mixing b)^2*d 0*d 1*w 2*w 3) * hp23 +
    ((mixing b)^2*d 0*d 2*w 1*w 3) * hp13 +
    ((mixing b)^2*d 0*d 3*w 1*w 2) * hp12 +
    ((mixing b)^2*d 1*d 2*w 0*w 3) * hp03 +
    ((mixing b)^2*d 1*d 3*w 0*w 2) * hp02 +
    ((mixing b)^2*d 2*d 3*w 0*w 1) * hp01 -
    ((mixing b)^3*d 1*d 2*d 3*w 0) * hd0 -
    ((mixing b)^3*d 0*d 2*d 3*w 1) * hd1 -
    ((mixing b)^3*d 0*d 1*d 3*w 2) * hd2 -
    ((mixing b)^3*d 0*d 1*d 2*w 3) * hd3

def referenceWeights (b : Base K) : Fin 4 → K :=
  ![G b,1,(b.w+b.z)*(b.z+2),b.w*(b.z+2)]

def referenceDiagonal (b : Base K) : Fin 4 → K :=
  ![(b.T+1)*(b.w+b.z)*W b,(b.A-b.T)*(b.w+b.z),
    -b.z*(b.A-b.T)*(b.T+1)*(b.w+b.z)*(b.z+2),-b.z*L b]

def reducedReference (b : Base K) : M4 (K := K) :=
  shifted (smallH1 b) (referenceWeights b) (fun i => mixing b*referenceDiagonal b i)

theorem first_combination_actual (b : Base K) :
    firstCombination b (referenceWeights b) (referenceDiagonal b) =
      -(b.A-b.T)*(b.T+1)*(b.w+b.z)*(b.A+1)*k b*b.w*(b.z+2) := by
  dsimp [firstCombination, referenceWeights, referenceDiagonal]
  simp only [G, G0, W, k]
  ring

theorem second_combination_actual (b : Base K) :
    secondCombination b (referenceWeights b) (referenceDiagonal b) =
      (b.w+b.z)*(b.A+1)*k b*L b := by
  dsimp [secondCombination, referenceWeights, referenceDiagonal]
  simp only [G, G0, W, L, k]
  ring

theorem graph_relation (b : Base K) :
    4*b.A*b.T*b.w-b.z*L b+(b.w+b.z)*W b = 0 := by
  simp only [W, L]
  ring

theorem linear_coefficient_actual (b : Base K) :
    linearCoefficient b (referenceWeights b) (referenceDiagonal b) = 0 := by
  unfold linearCoefficient
  rw [first_combination_actual, second_combination_actual]
  dsimp [referenceWeights, referenceDiagonal]
  ring

theorem constant_coefficient_actual (b : Base K) :
    constantCoefficient b (referenceWeights b) (referenceDiagonal b) = 0 := by
  calc
    _ = -(b.A-b.T)^2*(b.T+1)^2*(b.A+1)*k b*(b.w+b.z)^2*b.w*(b.z+2)^3*
        (4*b.A*b.T*b.w-b.z*L b+(b.w+b.z)*W b) := by
      unfold constantCoefficient
      rw [first_combination_actual, second_combination_actual]
      dsimp [referenceWeights, referenceDiagonal]
      ring
    _ = 0 := by rw [graph_relation, mul_zero]

theorem mixing_flip (b : Base K) : mixing (flip b) = -mixing b := by
  simp only [mixing, PhysicalSource.flip]
  ring

theorem reduced_reference_det_flip (b : Base K) :
    (reducedReference b).det = (reducedReference (flip b)).det := by
  have h := shifted_difference b (referenceWeights b) (referenceDiagonal b)
  rw [linear_coefficient_actual, constant_coefficient_actual] at h
  simp only [mul_zero, add_zero] at h
  apply sub_eq_zero.mp
  simpa only [reducedReference, mixing_flip,
    show referenceWeights (flip b) = referenceWeights b from rfl,
    show referenceDiagonal (flip b) = referenceDiagonal b from rfl] using h

theorem reference_factor (b : Base K) :
    P b 1 = (b.z+1) • reducedReference b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P, rowWeight, smallH, graphPoly, reducedReference, shifted,
      referenceWeights, referenceDiagonal, mixing, Matrix.smul_apply, smul_eq_mul] <;> ring

/-- The original two reference determinant polynomials coincide on
the entire six-parameter physical base, including its boundary. -/
theorem reference_det_flip (b : Base K) : (P b 1).det = (P (flip b) 1).det := by
  rw [reference_factor, reference_factor, Matrix.det_smul, Matrix.det_smul,
    Fintype.card_fin, reduced_reference_det_flip]
  rfl

end Brent.Paper2.Nonlinear.DonorReferenceDeterminant
