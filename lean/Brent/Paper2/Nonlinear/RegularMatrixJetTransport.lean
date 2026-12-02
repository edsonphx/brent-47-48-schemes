import Brent.Paper2.Nonlinear.RegularDualNumberTransport
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The derivative of a regular matrix inverse is determined by the
original inverse equation. This statement applies to arbitrary finite
matrix sizes and needs no physical source or graph-rank hypotheses. -/
namespace Brent.Paper2.Nonlinear.ModularRegularAt
open scoped BigOperators
noncomputable section
variable {R F E T I : Type*} [CommRing R] [Field F] [Field E] [CommRing T]
  [Fintype I] [DecidableEq I]
variable (C : Context R F E) (f : R →+* DualNumber T)

/-- Transporting a regular inverse gives the exact first-order inverse,
including its derivative. The generic field is not mapped to dual numbers. -/
theorem transportMatrix_inverse_jet_of_right_inverse
    {A B : Matrix I I F} {A₀ B₀ : Matrix I I E}
    (hA : MatAt C A A₀) (hB : MatAt C B B₀) (hBA : B * A = 1)
    (U V W : Matrix I I T) (hU : U * W = 1)
    (hJet : transportMatrix C f hA = fun i j =>
      (⟨U i j,V i j⟩ : DualNumber T)) :
    transportMatrix C f hB = fun i j =>
      (⟨W i j,(-(W * V * W)) i j⟩ : DualNumber T) := by
  apply transportMatrix_inverse_eq C f hA hB hBA
  rw [hJet]
  exact matrixJet_inverse_right U V W hU

/-- In a field the original constant determinant supplies the inverse,
so the transported derivative requires no additional matrix equation. -/
theorem transportMatrix_inverse_jet_of_det_ne {T : Type*} [Field T]
    (f : R →+* DualNumber T)
    {A B : Matrix I I F} {A₀ B₀ : Matrix I I E}
    (hA : MatAt C A A₀) (hB : MatAt C B B₀) (hBA : B * A = 1)
    (U V : Matrix I I T) (hU : U.det ≠ 0)
    (hJet : transportMatrix C f hA = fun i j =>
      (⟨U i j,V i j⟩ : DualNumber T)) :
    transportMatrix C f hB = fun i j =>
      (⟨U⁻¹ i j,(-(U⁻¹ * V * U⁻¹)) i j⟩ : DualNumber T) :=
  transportMatrix_inverse_jet_of_right_inverse C f hA hB hBA U V U⁻¹
    (Matrix.mul_nonsing_inv U (Ne.isUnit hU)) hJet

end
end Brent.Paper2.Nonlinear.ModularRegularAt
