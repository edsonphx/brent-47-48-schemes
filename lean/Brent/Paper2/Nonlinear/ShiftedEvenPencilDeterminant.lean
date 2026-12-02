import Brent.Paper2.Nonlinear.EvenPencilMinors
import Brent.Paper2.Nonlinear.DonorReferenceDeterminant
import Brent.Paper2.Nonlinear.HomogeneousGraphParity

/-! The flip difference for arbitrary diagonal translates of the original
full even pencil, separated into one source parameter and graph coefficients. -/
namespace Brent.Paper2.Nonlinear.ShiftedEvenPencilDeterminant
open PhysicalSource DonorPolynomial DonorReferenceMinors WeightedDiagonalDeterminant
open EvenPencilMinors
variable {K : Type*} [Field K] [CharZero K]
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def constantCoefficient (b : Base K) (x y : K) (w d : Fin 4 → K) : K :=
  4*b.A*b.T*(
    d 0*w 1*w 2*w 3*firstDirection b x y*(secondDirection b x y)^2 +
    d 1*w 0*w 2*w 3*(firstDirection b x y)^2*secondDirection b x y +
    d 2*w 0*w 1*w 3*(b.A+1)*k b*x*y^2 +
    d 3*w 0*w 1*w 2*(b.A+1)*k b*x^2*y) +
  2*(
    (b.A+1)*k b*firstDirection b x y*secondDirection b x y*d 0*d 1*w 2*w 3 +
    b.A*(b.T+1)*(firstDirection b x y*secondDirection b x y+(b.A+1)*k b*x*y)*
      d 0*d 2*w 1*w 3 +
    (b.A-b.T)*(b.A+1)*k b*x*y*d 0*d 3*w 1*w 2 +
    (b.A-b.T)*firstDirection b x y*secondDirection b x y*d 1*d 2*w 0*w 3 +
    (b.A+1)*k b*x*y*d 2*d 3*w 0*w 1) +
  d 1*d 2*d 3*w 0*firstDirection b x y +
  d 0*d 2*d 3*w 1*secondDirection b x y +
  d 0*d 1*d 3*w 2*(b.A+1)*k b*x +
  d 0*d 1*d 2*w 3*(b.A+1)*k b*y

theorem linear_coefficient_eq_quadric (b : Base K) (w d : Fin 4 → K) :
    DonorReferenceDeterminant.linearCoefficient b w d =
      HomogeneousGraphParity.quadric b.A (b.A-b.T) (b.T+1) w d := by
  dsimp [DonorReferenceDeterminant.linearCoefficient,
    DonorReferenceDeterminant.firstCombination, DonorReferenceDeterminant.secondCombination,
    HomogeneousGraphParity.quadric]
  ring

theorem constant_coefficient_eq_cubic (b : Base K) (x y : K) (w d : Fin 4 → K) :
    constantCoefficient b x y w d =
      HomogeneousGraphParity.cubic b.A (b.A-b.T) (b.T+1) (4*b.T) x y w d +
        2*(b.A+1)*k b*x*y*HomogeneousGraphParity.quadric b.A (b.A-b.T) (b.T+1) w d := by
  dsimp [constantCoefficient, HomogeneousGraphParity.cubic, HomogeneousGraphParity.quadric,
    HomogeneousGraphParity.scale, HomogeneousGraphParity.firstAxis,
    HomogeneousGraphParity.secondAxis, HomogeneousGraphParity.polar,
    firstDirection, secondDirection]
  simp only [k]
  ring

theorem shifted_difference (b : Base K) (x y : K) (w d : Fin 4 → K) :
    (shifted (pencil b x y) w (fun i => mixing b*d i)).det -
      (shifted (pencil (flip b) x y) w (fun i => -mixing b*d i)).det =
      4*b.r*b.s*(mixing b)^2*
        (-2*sourceParameter b x y*DonorReferenceDeterminant.linearCoefficient b w d+
          mixing b*constantCoefficient b x y w d) := by
  rw [det_shifted, det_shifted]
  have hd0 := EvenPencilMinors.diagonal_sum b x y 0
  have hd1 := EvenPencilMinors.diagonal_sum b x y 1
  have hd2 := EvenPencilMinors.diagonal_sum b x y 2
  have hd3 := EvenPencilMinors.diagonal_sum b x y 3
  dsimp [EvenPencilMinors.diagonalSum] at hd0 hd1 hd2 hd3
  dsimp [constantCoefficient, DonorReferenceDeterminant.linearCoefficient,
    DonorReferenceDeterminant.firstCombination, DonorReferenceDeterminant.secondCombination]
  linear_combination
    (w 0*w 1*w 2*w 3)*pencil_det_flip b x y -
    (mixing b*d 0*w 1*w 2*w 3)*EvenPencilMinors.minor_triple_omit_zero b x y -
    (mixing b*d 1*w 0*w 2*w 3)*EvenPencilMinors.minor_triple_omit_one b x y -
    (mixing b*d 2*w 0*w 1*w 3)*EvenPencilMinors.minor_triple_omit_two b x y -
    (mixing b*d 3*w 0*w 1*w 2)*EvenPencilMinors.minor_triple_omit_three b x y +
    ((mixing b)^2*d 0*d 1*w 2*w 3)*EvenPencilMinors.minor_pair_two_three b x y +
    ((mixing b)^2*d 0*d 2*w 1*w 3)*EvenPencilMinors.minor_pair_one_three b x y +
    ((mixing b)^2*d 0*d 3*w 1*w 2)*EvenPencilMinors.minor_pair_one_two b x y +
    ((mixing b)^2*d 1*d 2*w 0*w 3)*EvenPencilMinors.minor_pair_zero_three b x y +
    ((mixing b)^2*d 1*d 3*w 0*w 2)*EvenPencilMinors.minor_pair_zero_two b x y +
    ((mixing b)^2*d 2*d 3*w 0*w 1)*EvenPencilMinors.minor_pair_zero_one b x y -
    ((mixing b)^3*d 1*d 2*d 3*w 0)*hd0 -
    ((mixing b)^3*d 0*d 2*d 3*w 1)*hd1 -
    ((mixing b)^3*d 0*d 1*d 3*w 2)*hd2 -
    ((mixing b)^3*d 0*d 1*d 2*w 3)*hd3

end Brent.Paper2.Nonlinear.ShiftedEvenPencilDeterminant
