import Brent.Paper2.Nonlinear.CyclicMatrixCentralizer
import Brent.Paper2.Nonlinear.MatrixReferenceExchange
import Brent.Paper2.Nonlinear.GraphMarkedCrossClosure
import Brent.Paper2.Residual.ActualOddReferenceCyclicity

/-! Bind the parity-reference cross to the unchanged marked receiving
family. The second-reference generator is independently cyclic on the
original marked source. This allows its cross identity to close all
four odd rows together, without a separate scalar-row certificate. -/
namespace Brent.Paper2.Nonlinear.OddReferenceMarkedClosure
open Residual Receiving
open ActualReceiverRemainder (value iRef iRef_nonzero)
open ActualOddReferenceCyclicity (reference generator)
open MarkedDescentFinal (Z)
open MarkedOdd (B C)
open RelativeSpectralCoordinates (rowData)
noncomputable section

def inverseFirstOdd : ActualReceiverRemainder.M := iRef*inv reference

theorem inverseFirstOdd_left : inverseFirstOdd*B=1 := by
  change (iRef*inv reference)*(reference*inv iRef)=1
  calc
    _ = iRef*(inv reference*reference)*inv iRef := by noncomm_ring
    _ = 1 := by
      rw [inv_left _ ActualOddReferenceCyclicity.reference_nonzero,mul_one,
        inv_right _ iRef_nonzero]

theorem inverseFirstOdd_right : B*inverseFirstOdd=1 := by
  change (reference*inv iRef)*(iRef*inv reference)=1
  calc
    _ = reference*(inv iRef*iRef)*inv reference := by noncomm_ring
    _ = 1 := by
      rw [inv_left _ iRef_nonzero,mul_one,
        inv_right _ ActualOddReferenceCyclicity.reference_nonzero]

theorem normalized_change (h : Fin 4) :
    (value h*inv iRef)*inverseFirstOdd=value h*inv reference := by
  change (value h*inv iRef)*(iRef*inv reference)=value h*inv reference
  calc
    _ = value h*(inv iRef*iRef)*inv reference := by noncomm_ring
    _ = _ := by rw [inv_left _ iRef_nonzero,mul_one]

theorem generator_binding : Z*inverseFirstOdd=generator :=
  normalized_change 0

/-- This input is the cross in the chart whose reference is the first
original odd receiving slice. All units and cyclicity conditions are
already supplied by the original physical regular source. -/
theorem odd_commutation_of_reference_cross
    (hc : Commute generator (value 3*inv reference)) : Commute B C := by
  have hcyc : IsUnit (CyclicMatrixCentralizer.rowPowers (Z*inverseFirstOdd) 0) := by
    rw [generator_binding]
    exact ActualOddReferenceCyclicity.cyclic
  have hx : Commute (Z*inverseFirstOdd) (C*inverseFirstOdd) := by
    rw [generator_binding,show C*inverseFirstOdd=value 3*inv reference from normalized_change 3]
    exact hc
  exact CyclicMatrixCentralizer.commute_of_changed_reference Z B C inverseFirstOdd 0
    inverseFirstOdd_left inverseFirstOdd_right hcyc
    GraphMarkedCrossClosure.actual_first_marked_commutation hx

theorem four_rows_of_reference_cross
    (hc : Commute generator (value 3*inv reference)) :
    rowData (MarkedCyclicClosure.defect 3) 0=0 := by
  have hz : MarkedCyclicClosure.defect 3=0 :=
    sub_eq_zero.mpr (odd_commutation_of_reference_cross hc).eq
  rw [hz]
  rfl

theorem receiving_of_reference_cross
    (hc : Commute generator (value 3*inv reference)) :
    ActualPhysicalClosure.ReceivingCompatible :=
  ActualReceiverFinalComposition.receiving_of_two_commutes
    GraphMarkedCrossClosure.actual_first_marked_commutation
    (odd_commutation_of_reference_cross hc)

/-- The parity-transformed source naturally uses the second original
odd receiving slice as its reference. Exchange it with the cyclic
first odd reference using the two actual unit certificates. -/
theorem exchange_parity_reference
    (hc : Commute (value 2*inv (value 3)) (value 0*inv (value 3))) :
    Commute generator (value 3*inv reference) := by
  exact MatrixReferenceExchange.exchange (value 0) (value 2) (value 3)
    (inv (value 2)) (inv (value 3))
    (inv_left _ ActualOddReferenceCyclicity.reference_nonzero)
    (inv_right _ ActualOddReferenceCyclicity.reference_nonzero)
    (inv_left _ ActualOddReferenceCyclicity.other_reference_nonzero)
    (inv_right _ ActualOddReferenceCyclicity.other_reference_nonzero) hc

theorem odd_commutation_of_parity_cross
    (hc : Commute (value 2*inv (value 3)) (value 0*inv (value 3))) :
    Commute B C :=
  odd_commutation_of_reference_cross (exchange_parity_reference hc)

theorem four_rows_of_parity_cross
    (hc : Commute (value 2*inv (value 3)) (value 0*inv (value 3))) :
    rowData (MarkedCyclicClosure.defect 3) 0=0 :=
  four_rows_of_reference_cross (exchange_parity_reference hc)

theorem receiving_of_parity_cross
    (hc : Commute (value 2*inv (value 3)) (value 0*inv (value 3))) :
    ActualPhysicalClosure.ReceivingCompatible :=
  receiving_of_reference_cross (exchange_parity_reference hc)

end
end Brent.Paper2.Nonlinear.OddReferenceMarkedClosure
