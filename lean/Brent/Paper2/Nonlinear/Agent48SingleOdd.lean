import Brent.Paper2.Nonlinear.Agent65CyclicClosure

/-! Agent 12: replace both-chart odd vanishing by one physical
odd evaluation, using the actual weighted cyclicity certificate.
The final dependency is one cross family and the left odd chart. -/
namespace Brent.Paper2.Nonlinear.Agent48SingleOdd
open Agent33MarkedDescentRoots Agent33MarkedDescentField Agent33MarkedDescentNaturality
open Agent33MarkedDescentChart Agent33MarkedDescentFinal
open Agent46FinalTheorem
open Agent48WeightedCyclicity (weighted weighted_krylov weighted_binding)
open Residual Receiving
open RelativeSpectralCoordinates (krylov eq_of_cyclic_row)
open ActualReceiverCyclic (gen)
open ActualReceiverRemainder (value iRef)
open Receiving.ActualCrossQuotient
open Agent27RankSource (base firstRoot secondRoot)
open scoped BigOperators
noncomputable section
local instance : DecidableEq Extension := Classical.decEq _
local instance : DecidableEq GenericField := Classical.decEq _
local instance : DecidableEq FormalField := Classical.decEq _

/-- A cyclic row implies a commutative centralizer. Construct the
polynomial coefficients from the inverse Krylov matrix; this is
not an assumption about a spectrum or diagonalizability. -/
theorem centralizer_commutes (T B C : M) (ht : IsUnit (krylov T))
    (hb : Commute T B) (hc : Commute T C) : Commute B C := by
  exact Agent65CyclicClosure.cyclic_centralizer_commutes T B C ht hb hc

/-- Single left-chart odd relation and a single cross relation
give both original commutators, without invertibility of either
odd slice and without the right-chart odd relation. -/
theorem original_commutes_single_odd
    (hc : CommutatorIdentities.cross Hm Jl (N 0)=0)
    (ho : CommutatorIdentities.odd (N 0) (N 1) Jl=0) :
    Commute (V 0*Fref) (V 2*Fref) ∧
      Commute (V 2*Fref) (V 3*Fref) := by
  exact Agent65CyclicClosure.original_commutes_one_odd hc ho

/-- Only 224 left-chart coefficients are requested. The other 224
entries of the full packed vector are not assumptions of this result. -/
def LeftOddRows : Prop :=
  ∀ (g : Fin 2) (k : Fin 7) (i j : Fin 4),
    Agent29FinalRemainder.packed base gv firstRoot secondRoot
      (Agent28OddJetCoefficients.column g 0 k i j)=0

theorem left_coefficients (h : LeftOddRows) (k : Fin 7) :
    Agent29FinalRemainder.coefficient base gv firstRoot secondRoot 0 k=0 := by
  ext i j
  by_cases he : i.val/4=j.val/4
  · let g : Fin 2 := Fin.ofNat 2 (i.val/4)
    let a : Fin 4 := Fin.ofNat 4 i.val
    let d : Fin 4 := Fin.ofNat 4 j.val
    have hi := i.isLt
    have hj := j.isLt
    have hia : Agent28OddJetCoefficients.physIndex g a=i := by
      apply Fin.ext
      change 4*((i.val/4)%2)+i.val%4=i.val
      omega
    have hjd : Agent28OddJetCoefficients.physIndex g d=j := by
      apply Fin.ext
      change 4*((i.val/4)%2)+j.val%4=j.val
      omega
    have hz := h g k a d
    rw [Agent29FinalRemainder.packed_column,hia,hjd] at hz
    exact hz
  · exact Agent29FinalRemainder.coefficient_even generic_open 0 k i j he

theorem odd_left_of_rows (h : LeftOddRows) :
    CommutatorIdentities.odd (N 0) (N 1) Jl=0 := by
  have he := Agent29FinalRemainder.physical_lift genericMap generic_open
    Agent34PhysicalUnits.actual_ccd_nonzero (Agent34PhysicalUnits.receiver_reference 0)
    (Agent34PhysicalUnits.omega_nonzero 0) 0 chartLeft chartRight chart_cubic
  change CommutatorIdentities.odd (N 0) (N 1) Jl=_ at he
  rw [he]
  simp [Agent29FinalRemainder.liftSeven,left_coefficients h]

theorem marked_receiving_of_single_odd
    (hc : CommutatorIdentities.cross Hm Jl (N 0)=0)
    (ho : CommutatorIdentities.odd (N 0) (N 1) Jl=0) :
    ActualPhysicalClosure.ReceivingCompatible := by
  exact Agent65CyclicClosure.marked_receiving_of_one_cross_one_odd hc ho

theorem dimension_rank_of_one_axes_left_odd (ha : OneAxes) (ho : LeftOddRows) :
    ringKrullDim DPS48LocalRing=151 ∧ actualJacobian.rank=2153 :=
  dps48_dimension_and_rank (marked_receiving_of_single_odd
    (one_cross ha) (odd_left_of_rows ho))

end
end Brent.Paper2.Nonlinear.Agent48SingleOdd
