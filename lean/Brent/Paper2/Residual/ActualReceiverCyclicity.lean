import Brent.Paper2.Residual.ActualReceivingMatrices
import Brent.Paper2.Residual.RelativeAggregateRegular
import Brent.Paper2.Residual.RegularSpectralCoordinates
import Brent.Paper2.Residual.ReceivingCyclicReduction

/-! Cyclicity of the original marked receiving generator, using its exact
rational residue and the unchanged regular lifts at the selected formal root.
The geometric local-ring comparison and physical rank replay are separate. -/
namespace Brent.Paper2.Residual.ActualReceiverCyclic
open scoped BigOperators
open Nonlinear Receiving RegularAt
open RelativeSourceSubstitution (K ctx)
open RelativeSpectralCoordinates (krylov det_unit_of_regular krylov_regular)
open ActualReceiverRemainder (M value iRef)
noncomputable section

def anchorReference : Matrix (Fin 8) (Fin 8) Rat :=
  receiving anchorSource anchorInput 1

def anchorGenerator : Matrix (Fin 8) (Fin 8) Rat :=
  receiving anchorSource anchorInput 2*inv anchorReference

def gen : M := value 2*inv iRef

theorem anchor_reference_nonzero : anchorReference.det≠0 := by
  exact ReceivingCyclicReduction.reference_nonzero

theorem ref_regular : MatAt ctx iRef anchorReference :=
  RelativeAggregateRegular.receiving_regular 1

theorem gen_regular : MatAt ctx gen anchorGenerator :=
  matrix_mul ctx (RelativeAggregateRegular.receiving_regular 2)
    (matrix_inv ctx ref_regular anchor_reference_nonzero)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem anchor_cyclic : (krylov anchorGenerator).det≠0 := by
  simpa only [anchorGenerator,anchorReference] using ReceivingCyclicReduction.anchor_cyclic

theorem cyclic : IsUnit (krylov gen) :=
  det_unit_of_regular ctx (krylov_regular ctx gen_regular) anchor_cyclic

end
end Brent.Paper2.Residual.ActualReceiverCyclic
