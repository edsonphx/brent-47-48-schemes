import Brent.Paper2.Residual.ActualReceiverCyclic

/-! Cyclicity after changing the receiving reference to its first odd
slice.  Both rational computations below are only nonvanishing checks.
The original regular lifts transport them to the same marked source
and selected formal root used by `ActualReceiverRemainder.value`. -/
namespace Brent.Paper2.Residual.ActualOddReferenceCyclicity
open Nonlinear Receiving RegularAt
open RelativeSourceSubstitution (ctx)
open RelativeSpectralCoordinates (krylov krylov_regular det_unit_of_regular)
open ActualReceiverRemainder (M value)
noncomputable section

def anchorReference : Matrix (Fin 8) (Fin 8) Rat :=
  receiving anchorSource anchorInput 2

def anchorGenerator : Matrix (Fin 8) (Fin 8) Rat :=
  receiving anchorSource anchorInput 0 * inv anchorReference

/-- The reference is an original receiving slice, evaluated at the
original formal input.  There is no replacement root in this definition. -/
def reference : M := value 2

def generator : M := value 0 * inv reference

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem anchor_reference_nonzero : anchorReference.det ≠ 0 := by decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem anchor_cyclic : (krylov anchorGenerator).det ≠ 0 := by decide

theorem reference_regular : MatAt ctx reference anchorReference :=
  RelativeAggregateRegular.receiving_regular 2

theorem reference_nonzero : reference.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp
    (det_unit_of_regular ctx reference_regular anchor_reference_nonzero)).ne_zero

theorem generator_regular : MatAt ctx generator anchorGenerator :=
  matrix_mul ctx (RelativeAggregateRegular.receiving_regular 0)
    (matrix_inv ctx reference_regular anchor_reference_nonzero)

/-- Unconditional cyclicity of the actual receiving ratio obtained
by using the first odd slice as reference.  Nonvanishing at the
original rational anchor proves only this open condition. -/
theorem cyclic : IsUnit (krylov generator) :=
  det_unit_of_regular ctx (krylov_regular ctx generator_regular) anchor_cyclic

end
end Brent.Paper2.Residual.ActualOddReferenceCyclicity
