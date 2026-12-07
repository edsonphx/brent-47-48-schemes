import Brent.Paper2.Nonlinear.SourceParityInvolution
import Brent.Paper2.Nonlinear.ParityGaugeAlgebra

/-! Matrix form of the original source parity identities.
Both donor and receiver use the same certified constant gauges. -/
namespace Brent.Paper2.Nonlinear.PhysicalSource
variable {F : Type*} [Field F] [CharZero F]

/-- The same two constant gauges apply to every physical donor slice. -/
theorem D_odd_parity_matrix (b : Base F) (o : UnitOpen b) (h : Fin 2) :
    D b (parityOddIndex h) =
      parityLeftGauge * D (parityInvolution b) (parityEvenIndex h) * parityRightGauge := by
  ext i j
  rw [mul_parityRightGauge]
  simp only [parityLeftGauge, Matrix.diagonal_mul]
  exact D_parityInvolution_entry b o h i j

theorem R_odd_parity_matrix (b : Base F) (o : UnitOpen b) (h : Fin 2) :
    R b (parityOddIndex h) =
      parityLeftGauge * R (parityInvolution b) (parityEvenIndex h) * parityRightGauge := by
  ext i j
  rw [mul_parityRightGauge]
  simp only [parityLeftGauge, Matrix.diagonal_mul]
  exact R_parityInvolution_entry b o h i j

theorem D_even_parity_matrix (b : Base F) (o : UnitOpen b) (h : Fin 2) :
    D (parityInvolution b) (parityEvenIndex h) =
      parityLeftGauge * D b (parityOddIndex h) * parityRightGauge :=
  parity_matrix_reverse _ _ (D_odd_parity_matrix b o h)

theorem R_even_parity_matrix (b : Base F) (o : UnitOpen b) (h : Fin 2) :
    R (parityInvolution b) (parityEvenIndex h) =
      parityLeftGauge * R b (parityOddIndex h) * parityRightGauge :=
  parity_matrix_reverse _ _ (R_odd_parity_matrix b o h)

end Brent.Paper2.Nonlinear.PhysicalSource
