import Brent.Paper2.Nonlinear.ShiftedEvenPencilDeterminant
import Brent.Paper2.Nonlinear.GraphPolynomialPolarization
import Brent.Paper2.Nonlinear.DiagonalCofactorPolarization

/-! The first diagonal coefficient of the original shifted-pencil parity
identity. Four evaluations extract a polynomial coefficient exactly; no
matrix inverse, nonsingularity assumption, or scalar specialization is used. -/
namespace Brent.Paper2.Nonlinear.ShiftedEvenPencilPolarization
open PhysicalSource DonorReferenceMinors WeightedDiagonalDeterminant EvenPencilMinors
open GraphPolynomialPolarization DiagonalCofactorPolarization QuarticCoefficientSampling
variable {K : Type*} [Field K] [CharZero K]
set_option Elab.async false

theorem cofactor_difference (b : Base K) (x y : K) (v g e : Fin 4 → K) :
    value (shifted (pencil b x y) v (fun i => mixing b*g i))
      (fun i => mixing b*e i)+
    value (shifted (pencil (flip b) x y) v (fun i => -mixing b*g i))
      (fun i => mixing b*e i)=
    -(4*b.r*b.s*(mixing b)^2)*
      (-2*sourceParameter b x y*quadricPolar b.A (b.A-b.T) (b.T+1) v g e+
        mixing b*(cubicPolar b.A (b.A-b.T) (b.T+1) (4*b.T) x y v g e+
          2*(b.A+1)*k b*x*y*quadricPolar b.A (b.A-b.T) (b.T+1) v g e)) := by
  let f : K → K := fun a =>
    (shifted (pencil b x y) v (fun i => mixing b*(g i+a*e i))).det-
      (shifted (pencil (flip b) x y) v
        (fun i => -mixing b*(g i+a*e i))).det
  have hscalar : f = fun a =>
      (4*b.r*b.s*(mixing b)^2)*
        ((-2*sourceParameter b x y)*
          HomogeneousGraphParity.quadric b.A (b.A-b.T) (b.T+1) v (fun i => g i+a*e i)+
          mixing b*(HomogeneousGraphParity.cubic b.A (b.A-b.T) (b.T+1) (4*b.T)
            x y v (fun i => g i+a*e i)+
            (2*(b.A+1)*k b*x*y)*
              HomogeneousGraphParity.quadric b.A (b.A-b.T) (b.T+1) v
                (fun i => g i+a*e i))) := by
    funext a
    dsimp only [f]
    rw [ShiftedEvenPencilDeterminant.shifted_difference,
      ShiftedEvenPencilDeterminant.linear_coefficient_eq_quadric,
      ShiftedEvenPencilDeterminant.constant_coefficient_eq_cubic]
  have hpoly : linearSample f =
      12*(4*b.r*b.s*(mixing b)^2)*
        (-2*sourceParameter b x y*quadricPolar b.A (b.A-b.T) (b.T+1) v g e+
          mixing b*(cubicPolar b.A (b.A-b.T) (b.T+1) (4*b.T) x y v g e+
            2*(b.A+1)*k b*x*y*quadricPolar b.A (b.A-b.T) (b.T+1) v g e)) := by
    rw [hscalar]
    simp only [linear_sample_mul,linear_sample_add,quadric_extraction,cubic_extraction]
    ring
  have hleft (a : K) :
      shifted (pencil b x y) v (fun i => mixing b*(g i+a*e i)) =
        translated (shifted (pencil b x y) v (fun i => mixing b*g i))
          (fun i => -(mixing b*e i)) a := by
    ext i j
    by_cases hij : i=j
    · subst j
      simp [shifted,translated,Matrix.add_apply,Matrix.diagonal_apply]
      ring
    · simp [shifted,translated,Matrix.add_apply,Matrix.diagonal_apply,hij]
  have hright (a : K) :
      shifted (pencil (flip b) x y) v (fun i => -mixing b*(g i+a*e i)) =
        translated (shifted (pencil (flip b) x y) v (fun i => -mixing b*g i))
          (fun i => mixing b*e i) a := by
    ext i j
    by_cases hij : i=j
    · subst j
      simp [shifted,translated,Matrix.add_apply,Matrix.diagonal_apply]
      ring
    · simp [shifted,translated,Matrix.add_apply,Matrix.diagonal_apply,hij]
  have hmatrix : linearSample f =
      -12*(value (shifted (pencil b x y) v (fun i => mixing b*g i))
        (fun i => mixing b*e i)+
        value (shifted (pencil (flip b) x y) v (fun i => -mixing b*g i))
          (fun i => mixing b*e i)) := by
    have hf : f = fun a =>
        (translated (shifted (pencil b x y) v (fun i => mixing b*g i))
          (fun i => -(mixing b*e i)) a).det-
        (translated (shifted (pencil (flip b) x y) v (fun i => -mixing b*g i))
          (fun i => mixing b*e i) a).det := by
      funext a
      dsimp only [f]
      rw [hleft,hright]
    rw [hf,paired_extraction]
  apply mul_left_cancel₀ (show (12 : K)≠0 by norm_num)
  linear_combination hmatrix-hpoly

end Brent.Paper2.Nonlinear.ShiftedEvenPencilPolarization
