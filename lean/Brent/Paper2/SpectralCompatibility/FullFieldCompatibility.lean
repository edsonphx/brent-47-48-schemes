import Brent.Paper2.DPS48Closure

/-! Publication item 47: explicitly bind both reduced cross families
and the odd family to all three commutators of the original receiving
matrices. No evaluation at the rank-witness point is substituted for
a characteristic-zero field identity. -/
namespace Brent.Paper2.SpectralCompatibility.FullFieldCompatibility

open Nonlinear
open Nonlinear.MarkedDescentChart Nonlinear.MarkedDescentFinal
open Nonlinear.MarkedDescentField Nonlinear.MarkedDescentRoots
open Nonlinear.Receiving
open Residual.ActualReceiverRemainder (value iRef)

noncomputable section
local instance : DecidableEq Extension := Classical.decEq _
local instance : DecidableEq FormalField := Classical.decEq _

/-- Both physical graph choices give the entire reduced coefficient
identities in the original generic field. -/
theorem full_generic_coefficients (o : Fin 2) :
    CrossZeros ∧ OddZeros :=
  ⟨ActualGraphCrossClosure.actual_cross_zeros o,
   ActualMarkedOddClosure.actual_odd_zeros o⟩

/-- Both odd slices, both even reference pencils, and the odd--odd
commutators in the actual extension. -/
theorem full_extension_commutators :
    (∀ h : Fin 2, CommutatorIdentities.cross Hm Jl (N h) = 0 ∧
      CommutatorIdentities.cross Hl Jm (N h) = 0) ∧
    CommutatorIdentities.odd (N 0) (N 1) Jl = 0 ∧
    CommutatorIdentities.odd (N 0) (N 1) Jm = 0 := by
  obtain ⟨hc, ho⟩ := full_generic_coefficients 0
  exact ⟨fun h => ⟨cross_left hc h, cross_right hc h⟩,
    odd_left ho, odd_right ho⟩

/-- The original actual reference and both cancellation scalars are
nonzero. The left normalization uses these exact scalars. -/
theorem original_cancellation_units :
    Iref.det ≠ 0 ∧ ql ≠ 0 ∧ qoActual ≠ 0 :=
  ⟨Iref_nonzero, ql_nonzero, qo_nonzero⟩

/-- The manuscript's three nontrivial pairwise commutators of
the ORIGINAL receiving matrices normalized by the same actual
reference. In particular include the (0,3) cross commutator,
not just the two commutators needed by the prior closure interface. -/
theorem original_receiving_commutators :
    Commute (value 0 * inv iRef) (value 2 * inv iRef) ∧
    Commute (value 0 * inv iRef) (value 3 * inv iRef) ∧
    Commute (value 2 * inv iRef) (value 3 * inv iRef) := by
  obtain ⟨hc, ho⟩ := full_generic_coefficients 0
  have h := original_commutes hc ho
  exact ⟨descend_commute 0 2 h.1,
    descend_commute 0 3 (original_cross_of_reduced 1 (cross_left hc 1)),
    descend_commute 2 3 h.2⟩

theorem publication_receiving_compatibility :
    (∀ o : Fin 2, CrossZeros ∧ OddZeros) ∧
    Residual.ActualPhysicalClosure.ReceivingCompatible :=
  ⟨full_generic_coefficients,
    marked_receiving (full_generic_coefficients 0).1
      (full_generic_coefficients 0).2⟩

end
end Brent.Paper2.SpectralCompatibility.FullFieldCompatibility
