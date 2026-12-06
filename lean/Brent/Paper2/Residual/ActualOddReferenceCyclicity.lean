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

def anchorOtherReference : Matrix (Fin 8) (Fin 8) Rat :=
  receiving anchorSource anchorInput 3

/-- The reference is an original receiving slice, evaluated at the
original formal input.  There is no replacement root in this definition. -/
def reference : M := value 2

def generator : M := value 0 * inv reference

def otherReference : M := value 3

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem anchor_reference_nonzero : anchorReference.det ≠ 0 := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem anchor_cyclic : (krylov anchorGenerator).det ≠ 0 := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem anchor_other_reference_nonzero : anchorOtherReference.det ≠ 0 := by decide +kernel

theorem reference_regular : MatAt ctx reference anchorReference :=
  RelativeAggregateRegular.receiving_regular 2

theorem reference_nonzero : reference.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp
    (det_unit_of_regular ctx reference_regular anchor_reference_nonzero)).ne_zero

theorem other_reference_regular : MatAt ctx otherReference anchorOtherReference :=
  RelativeAggregateRegular.receiving_regular 3

/-- The other original odd slice can also serve as reference for
the parity-transported first cross. -/
theorem other_reference_nonzero : otherReference.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp
    (det_unit_of_regular ctx other_reference_regular anchor_other_reference_nonzero)).ne_zero

theorem generator_regular : MatAt ctx generator anchorGenerator :=
  matrix_mul ctx (RelativeAggregateRegular.receiving_regular 0)
    (matrix_inv ctx reference_regular anchor_reference_nonzero)

/-- Unconditional cyclicity of the actual receiving ratio obtained
by using the first odd slice as reference.  Nonvanishing at the
original rational anchor proves only this open condition. -/
theorem cyclic : IsUnit (krylov generator) :=
  det_unit_of_regular ctx (krylov_regular ctx generator_regular) anchor_cyclic

/-- Exact normalization relation to the original even reference
and original first odd generator.  This is the ratio whose cyclicity
can close the parity-transported commutator conditions. -/
theorem generator_binding :
    generator = (value 0 * inv ActualReceiverRemainder.iRef) *
      inv ActualReceiverCyclic.gen := by
  have hi : inv ActualReceiverCyclic.gen =
      ActualReceiverRemainder.iRef * inv reference := by
    apply inv_of_right
    change (reference * inv ActualReceiverRemainder.iRef) *
      (ActualReceiverRemainder.iRef * inv reference) = 1
    calc
      _ = reference * (inv ActualReceiverRemainder.iRef *
          ActualReceiverRemainder.iRef) * inv reference := by noncomm_ring
      _ = 1 := by
        rw [inv_left _ ActualReceiverRemainder.iRef_nonzero, mul_one,
          inv_right _ reference_nonzero]
  rw [hi]
  change value 0 * inv reference = _
  rw [← mul_assoc, mul_assoc (value 0),
    inv_left _ ActualReceiverRemainder.iRef_nonzero, mul_one]

end
end Brent.Paper2.Residual.ActualOddReferenceCyclicity
