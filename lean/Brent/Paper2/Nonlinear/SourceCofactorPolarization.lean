import Brent.Paper2.Nonlinear.AdjugateCubicPolarization
import Brent.Paper2.Nonlinear.SourceCofactorPattern

/-! Both mixed cofactor coefficients have the same nine source positions.
Cubic polarization keeps its integer factor and needs no cancellation. -/
namespace Brent.Paper2.Nonlinear.SourceCofactorPolarization
open Receiving.SpectralCofactorSource Receiving.AdjugateCubicPolarization
open SourceCofactorPattern SourceParityInterpolation
variable {K : Type*} [CommRing K]

def firstCoefficient (a b : Fin 52 → K) : Fin 9 → K :=
  coefficient (a+b)-coefficient (a-b)-(2 : K) • coefficient b

def secondCoefficient (a b : Fin 52 → K) : Fin 9 → K :=
  coefficient (a+b)+coefficient (a-b)-(2 : K) • coefficient a

theorem first_expansion (a b : Fin 52 → K) (s r : K) :
    2*(Matrix.trace (adjCoeff (matrix a s r) (matrix b s r) 1)-
      Matrix.trace (adjCoeff (matrix a (-s) (-r)) (matrix b (-s) (-r)) 1))=
      value (firstCoefficient a b) s r := by
  have hp := trace_coefficient_one (matrix a s r) (matrix b s r)
  have hn := trace_coefficient_one (matrix a (-s) (-r)) (matrix b (-s) (-r))
  simp only [firstCoefficient,value_sub,value_smul,← parity_expansion,
    parityTrace,matrix_add,matrix_sub]
  linear_combination hp-hn

theorem second_expansion (a b : Fin 52 → K) (s r : K) :
    2*(Matrix.trace (adjCoeff (matrix a s r) (matrix b s r) 2)-
      Matrix.trace (adjCoeff (matrix a (-s) (-r)) (matrix b (-s) (-r)) 2))=
      value (secondCoefficient a b) s r := by
  have hp := trace_coefficient_two (matrix a s r) (matrix b s r)
  have hn := trace_coefficient_two (matrix a (-s) (-r)) (matrix b (-s) (-r))
  simp only [secondCoefficient,value_add,value_sub,value_smul,← parity_expansion,
    parityTrace,matrix_add,matrix_sub]
  linear_combination hp-hn

end Brent.Paper2.Nonlinear.SourceCofactorPolarization
