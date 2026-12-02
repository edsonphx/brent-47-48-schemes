import Brent.Paper2.Nonlinear.Agent44OddClosureBoundary
import Brent.Paper2.Nonlinear.Agent44OddClosurePivot

/-! Assembly of the marked odd kernel. The hypotheses are the
remaining exact physical identities, not rank, sampled vanishing,
or an assumption of the desired odd coefficient conclusion. -/
namespace Brent.Paper2.Nonlinear.Agent44OddClosure
open scoped BigOperators
open Receiving PhysicalSource
open Receiving.ActualNumerators Receiving.ActualCrossQuotient
open Receiving.ActualOddRulingDegree (cubicAxis quadraticAxis)
open Agent30OddRankSource (K base firstRoot secondRoot)
open Agent30OddRankActual (physical)
open Agent30OddRankCentralizer (secondGeneric)
open Agent30OddRankBoundary (genericQuadratic)
noncomputable section
local instance : DecidableEq K := Classical.decEq K
set_option maxHeartbeats 0

def BoundaryClosure : Prop :=
  ∀ ch : Fin 2,
    CommutatorIdentities.odd
      (liftAffine boundaryOf
        (oddAffine (EtaArchive.actualSource base) actualInput firstRoot secondRoot 0)
        boundaryX secondGeneric)
      (liftAffine boundaryOf
        (oddAffine (EtaArchive.actualSource base) actualInput firstRoot secondRoot 1)
        boundaryX secondGeneric)
      (liftAffine boundaryOf
        (Receiving.Agent29FinalRemainder.inverseSlots base firstRoot secondRoot ch)
        boundaryX secondGeneric)=0

def CubicRulingClosure : Prop :=
  ∀ g : Fin 2, weightedDifference false
    (cubicAxis base actualInput firstRoot secondRoot)
    (cubicAxis base actualInput secondRoot firstRoot) g=0

def QuadraticRulingClosure : Prop :=
  ∀ g : Fin 2, weightedDifference true
    (quadraticAxis base actualInput firstRoot secondRoot)
    (quadraticAxis base actualInput secondRoot firstRoot) g=pivotCorrection g

/-- All 296 polynomial row templates for the marked physical vector
are supplied by these four named exact physical obligations. -/
theorem oddZeros_of_physical_closure
    (hx : Agent33MarkedDescentChart.CrossZeros)
    (hB : BoundaryClosure)
    (h3 : CubicRulingClosure)
    (h2 : QuadraticRulingClosure) :
    Agent33MarkedDescentChart.OddZeros := by
  apply vector_is_marked.mpr
  apply Agent30OddRankElimination.physical_kernel_of_rows vector (interior_rows hx)
  · intro i
    rw [← evalIndex_decode i,boundary_physical_binding]
    rw [hB _] <;> rfl
  · intro i hi
    by_cases hin : i.val<232
    · exact infinity_rows i hi hin
    · have h104 : ¬i.val<104 := by omega
      have h168 : ¬i.val<168 := by omega
      simp only [Agent30OddRankPolynomial.row,if_neg h104,if_neg h168,if_neg hin]
      by_cases hr : i.val<264
      · rw [if_pos hr,cubic_row_exact,h3 _] <;> rfl
      · rw [if_neg hr,quadratic_row_exact,h2 _,sub_self] <;> rfl

end
end Brent.Paper2.Nonlinear.Agent44OddClosure
