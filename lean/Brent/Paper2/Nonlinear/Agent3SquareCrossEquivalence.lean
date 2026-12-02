import Brent.Paper2.Nonlinear.Agent147CentralizerClosure

/-! Agent 3 (partial result): exact equivalence of the second
marked cross and the second square commutation, conditional only
on the first marked cross. This does not establish either of the
equivalent physical identities. In particular, it does not use the
odd commutation or ReceivingCompatible to prove the square identity.
-/
namespace Brent.Paper2.Nonlinear.Agent3SquareCrossEquivalence
open scoped BigOperators
open Residual Receiving
open Agent33MarkedDescentFinal (Z)
open Agent72MarkedOdd (B C)
open ActualReceiverCyclic (gen)
open ActualReceiverRemainder (value iRef)
open Agent76FinalClosure (slice defect)
open RelativeSpectralCoordinates (rowData)
noncomputable section

/-- The first cross puts the actual even slice in the algebra of
the even powers of the actual cyclic odd generator. Consequently
any matrix commuting with its square also commutes with Z. -/
theorem second_cross_of_square
    (hZB : Commute Z B)
    (hs : Commute (gen^2) (slice 3)) :
    Commute Z C := by
  change Commute (value 0*inv iRef) (slice 3)
  have h0 : Commute gen (value 0*inv iRef) := hZB.symm
  rw [ActualReceiverCyclic.slice_recovery 0 h0]
  show _*_=_*_
  rw [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hi : Commute (gen^(2*i.val+(0 : Fin 4).val/2)) (slice 3) := by
    change Commute (gen^(2*i.val)) (slice 3)
    rw [pow_mul]
    exact hs.pow_left i.val
  rw [Matrix.smul_mul,Matrix.mul_smul,hi.eq]

/-- There is no loss of mathematical strength in replacing the
second square obligation by the exact second marked cross, after
the first cross. The converse uses the existing even centralizer
basis, not the desired odd commutator. -/
theorem square_iff_second_cross (hZB : Commute Z B) :
    Commute (gen^2) (slice 3) ↔ Commute Z C := by
  constructor
  · exact second_cross_of_square hZB
  · intro hZC
    exact Agent147CentralizerClosure.square_commutes_C hZB hZC

/-- Integration interface for the independent square and row
certificates. Neither hypothesis is proved by this file. -/
theorem odd_of_square_and_row
    (hs : Commute (gen^2) (slice 3))
    (hr : rowData (defect 3) 0=0) :
    Commute B C :=
  Agent76FinalClosure.commute_of_square_graded_row
    gen (slice 3) 0 ActualReceiverCyclic.cyclic
    Agent76FinalClosure.defect3_grade hs hr

end
end Brent.Paper2.Nonlinear.Agent3SquareCrossEquivalence
