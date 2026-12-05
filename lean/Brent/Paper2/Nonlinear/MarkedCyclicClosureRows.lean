import Brent.Paper2.Nonlinear.CyclicCommutatorRecovery
import Brent.Paper2.Residual.ActualReceiverFinalComposition

/-! Exact graded marked square-row criterion over the original formal field,
independent of the alternative generic odd-rank certificate. -/
namespace Brent.Paper2.Nonlinear.MarkedCyclicClosure
open scoped BigOperators
open Residual Receiving
open RelativeSpectralCoordinates
noncomputable section


section Marked
open ActualReceiverCyclic (gen cyclic gen_grade ref_grade)
open ActualReceiverRemainder (M value iRef iRef_nonzero)

def slice (i : Fin 4) : M := value i*inv iRef
def defect (i : Fin 4) : M := gen*slice i-slice i*gen

theorem slice_grade (i : Fin 4) : Graded (i.val/2) (slice i) := by
  unfold slice
  have h := graded_mul (RelativeActualPair.receiving_grade i)
    (RelativeActualPair.graded_inv_even iRef ref_grade iRef_nonzero)
  rwa [show (i.val/2+0)%2=i.val/2 by omega] at h

theorem defect0_grade : Graded 1 (defect 0) := by
  unfold defect
  exact graded_sub (graded_mul gen_grade (slice_grade 0))
    (graded_mul (slice_grade 0) gen_grade)

theorem defect3_grade : Graded 0 (defect 3) := by
  unfold defect
  exact graded_sub (graded_mul gen_grade (slice_grade 3))
    (graded_mul (slice_grade 3) gen_grade)

/-- The physical source criterion avoids all generic ordered-root
specializations. Its two square commutations and eight scalar row
entries are explicit obligations over the actual marked field. -/
theorem dimension_rank_of_marked_square_rows
    (h0 : Commute (gen^2) (slice 0))
    (h3 : Commute (gen^2) (slice 3))
    (r0 : rowData (defect 0) 1=0)
    (r3 : rowData (defect 3) 0=0) :
    ringKrullDim DPS48LocalRing=151 ∧ actualJacobian.rank=2153 := by
  have h02 : Commute gen (slice 0) :=
    commute_of_square_graded_row gen (slice 0) 1 cyclic defect0_grade h0 r0
  have h23 : Commute gen (slice 3) :=
    commute_of_square_graded_row gen (slice 3) 0 cyclic defect3_grade h3 r3
  exact ActualReceiverFinalComposition.dimension_and_rank_of_two_commutes
    h02.symm h23

end Marked
end
end Brent.Paper2.Nonlinear.MarkedCyclicClosure
