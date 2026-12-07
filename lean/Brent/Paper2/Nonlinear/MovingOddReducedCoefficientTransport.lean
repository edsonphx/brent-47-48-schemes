import Brent.Paper2.Nonlinear.ArchiveInverseJetTransport
import Brent.Paper2.Nonlinear.MovingOddCubicBinding
import Brent.Paper2.Nonlinear.MovingReducedCoefficientTransport
import Brent.Paper2.Nonlinear.OddDerivativePivot

/-! The full 448-entry odd remainder admits a lift through the
original regular ordered-root ring.  Both the affine inverse and
common cubic reciprocal are transported with their complete jets.
This permits differentiation of the exact infinity and cubic ruling
identities before any graph rank elimination is applied. -/
namespace Brent.Paper2.Nonlinear.MovingOddReducedCoefficientTransport
open Receiving PhysicalSource FirstJetPath CrossBoundary
open ActualNumerators ActualCrossReduction
open OddJetCoefficients OddInterior
open RankSource RankGraph GraphRankLocal (L)
open GraphRankPhysical (physicalBase)
open PhysicalReference (rulingRatio)
open RegularOrderedRootJet (localJet)
open MovingReferenceTransport ModularRegularAt
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
local instance : DecidableEq K := Classical.decEq _
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

private theorem inverse_pencil_lift {x : K} {a : E}
    (hx : At (ctx o) x a) (h : RankReference.RefAt o x a)
    (haR : (PhysicalReference.refR anchor a).det≠0)
    (haL : ((PhysicalReference.refR anchor a).transpose*Om anchor.physical).det≠0)
    (z w : L o)
    (hxjet : transport (ctx o) (localJet o) hx=
      rootJet (rulingRatio (physicalBase o)) z w)
    (hzR : (PhysicalReference.refR (physicalBase o) z).det≠0)
    (hzL : (ActualAffineInverse.Lfull (physicalBase o) z).det≠0)
    (right : Bool) :
    AffineLift o (inverseAffine base x right)
      (movingInverseAffine (physicalBase o) (rulingRatio (physicalBase o)) z w right) := by
  let C := ctx o
  let f := localJet o
  let dz := rootDot (rulingRatio (physicalBase o)) z w
  obtain ⟨J,hJe,_⟩ := matrix_lift C h.j0
  obtain ⟨V,hVe,_⟩ := matrix_lift C h.j1
  have hJj : J.map f=movingJ0 (physicalBase o) z dz := by
    rw [← transportMatrix_of_lift C f h.j0 J hJe]
    exact inverse_transport o hx h haR z dz hxjet hzR
  have hVj : V.map f=movingJ1 (physicalBase o) z dz := by
    rw [← transportMatrix_of_lift C f h.j1 V hVe]
    exact (inverse_slope_transport o hx h haR haL z dz hxjet hzR hzL).2
  refine ⟨![J,if right then 0 else V,if right then V else 0],?_,?_⟩
  · intro k
    cases right <;> fin_cases k <;> simp [inverseAffine,hJe,hVe]
  · intro k
    cases right <;> fin_cases k <;> simp [movingInverseAffine,hJj,hVj,dz]

/-- The original inverse slots and the archive inverse jet use the
same regular matrices, in both ordered root channels. -/
theorem inverse_affine_lift (ch : Fin 2) :
    AffineLift o (FinalRemainder.inverseSlots base firstRoot secondRoot ch)
      (inverseAffineJet (physicalBase o) (rulingRatio (physicalBase o))
        (graphRoot o) (graphOther o) ch) := by
  let op := GraphAxis.physical_graph_chart o 0 (physicalBase o).A⁻¹
  rw [ArchiveInverseJetTransport.actual_inverse_affine]
  fin_cases ch
  · exact inverse_pencil_lift o (first_regular o) (RankReference.left_regular o)
      (by fin_cases o <;> decide) (by fin_cases o <;> decide)
      _ _ (left_root_transport o) op.refL op.gramL false
  · exact inverse_pencil_lift o (RankReference.second_regular o) (RankReference.right_regular o)
      (by fin_cases o <;> decide) (by fin_cases o <;> decide)
      _ _ (right_root_transport o) op.refR op.gramR true

/-- All nine raw odd coefficients are lifted before the reduction. -/
theorem raw_coefficient_lift (ch : Fin 2) (i j : Fin 8) :
    ∃ n : CubicReduction.Coeff (Local o),
      CubicReduction.mapCoeff (emb o) n=
        FinalRemainder.unreduced base (OrderedCoverPhysicalUnits.orderedInput 0 0)
          firstRoot secondRoot ch i j ∧
      CubicReduction.mapCoeff (localJet o) n=
        oddCoeffJet (physicalBase o) (rulingRatio (physicalBase o))
          (graphRoot o) (graphOther o) ch i j := by
  obtain ⟨A,hAe,hAj⟩ := MovingReferenceTransport.odd_affine_lift o 0
  obtain ⟨C,hCe,hCj⟩ := MovingReferenceTransport.odd_affine_lift o 1
  obtain ⟨J,hJe,hJj⟩ := inverse_affine_lift o ch
  refine ⟨ringComm A J C i j,?_,?_⟩
  · rw [ringComm_map]
    simp only [hAe,hJe,hCe]
    rfl
  · rw [ringComm_map]
    simp only [hAj,hJj,hCj,OddJetSlotBinding.moving_affine_binding
      (physicalBase o) (rulingRatio (physicalBase o)) (graphRoot o) (graphOther o)
        (GraphRankLocal.distinct o)]
    rfl

/-- Exact lift of the common-pivot odd remainder, including the
first derivative of the reciprocal pivot. -/
theorem reduced_coefficient_lift (ch : Fin 2) (i j : Fin 8) :
    ∃ n : CubicReduction.Coeff (Local o),
      CubicReduction.mapCoeff (emb o) n=
        FinalRemainder.reduced base (OrderedCoverPhysicalUnits.orderedInput 0 0)
          firstRoot secondRoot ch i j ∧
      CubicReduction.mapCoeff (localJet o) n=
        actualReduced (physicalBase o) (rulingRatio (physicalBase o))
          (graphRoot o) (graphOther o) ch i j := by
  let C := ctx o
  let f := localJet o
  obtain ⟨n,hne,hnj⟩ := raw_coefficient_lift o ch i j
  obtain ⟨q,hqe,hqj⟩ := MovingCubicIdentity.cubic_regular_lift o
  let hc := OrderedCoverPhysicalUnits.chart_ccd_regular o
  let hi := ModularRegularAt.inv C hc (OrderedCoverPhysicalUnits.ccd_mark_nonzero o)
  let qi := lift C hi
  let Q := cubicJet (physicalBase o) (rulingRatio (physicalBase o))
    (graphRoot o) (graphOther o)
  have hqj' : CubicReduction.mapCoeff f q=Q := by
    rw [MovingOddCubicBinding.cubic_jet_binding]
    exact hqj
  have hqi : emb o qi=(ActualCubic.chartCoeff base firstRoot secondRoot).ccd⁻¹ :=
    lift_emb C hi
  have hcjet : transport C f hc=Q.ccd := by
    rw [transport_of_lift C f hc q.ccd (congrArg CubicReduction.Coeff.ccd hqe)]
    exact congrArg CubicReduction.Coeff.ccd hqj'
  have hQ : Q.ccd.fst≠0 := by
    rw [CrossComplement.graph_ratio o]
    exact OddDerivative.graph_cubic_jet_pivot o
  have hqij : f qi=pivotInv Q := by
    change transport C f hi=_
    apply transport_inv_eq C f hc (OrderedCoverPhysicalUnits.ccd_mark_nonzero o)
    rw [hcjet]
    exact pivot_cancel Q hQ
  refine ⟨CubicReduction.subtractMultiple n q (n.ccd*qi),?_,?_⟩
  · rw [CubicReduction.map_reduction,map_mul,hqi]
    change CubicReduction.subtractMultiple (CubicReduction.mapCoeff (emb o) n)
      (CubicReduction.mapCoeff (emb o) q)
      ((CubicReduction.mapCoeff (emb o) n).ccd*
        (ActualCubic.chartCoeff base firstRoot secondRoot).ccd⁻¹)=_
    rw [hne,hqe]
    simp only [FinalRemainder.reduced,CubicReduction.reduce,div_eq_mul_inv]
  · rw [CubicReduction.map_reduction,map_mul,hqij]
    change CubicReduction.subtractMultiple (CubicReduction.mapCoeff f n)
      (CubicReduction.mapCoeff f q)
      ((CubicReduction.mapCoeff f n).ccd*pivotInv Q)=_
    rw [hnj,hqj']
    rfl

private theorem vector_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (n : CubicReduction.Coeff R) (ch : Nat) (k : Fin 7) :
    f (CubicReduction.vector n ch k)=
      CubicReduction.vector (CubicReduction.mapCoeff f n) ch k := by
  fin_cases k <;> simp [CubicReduction.vector,CubicReduction.mapCoeff,apply_ite (f : R → S)]

/-- One regular lift of every entry of the actual packed vector. -/
theorem packed_lift :
    ∃ w : Fin 448 → Local o,
      (∀ j,emb o (w j)=FinalRemainder.packed base
        (OrderedCoverPhysicalUnits.orderedInput 0 0) firstRoot secondRoot j) ∧
      (∀ j,localJet o (w j)=graphPacked (physicalBase o)
        (GraphRankJet.p o) (graphRoot o) (graphOther o) j) := by
  choose n hne hnj using reduced_coefficient_lift o
  let w : Fin 448 → Local o := fun j =>
    CubicReduction.vector
      (n (chartIndex j) (physIndex (grade j) (Fin.ofNat 4 (j.val/4)))
        (physIndex (grade j) (Fin.ofNat 4 j.val))) (chartIndex j).val (monIndex j)
  refine ⟨w,?_,?_⟩
  · intro j
    rw [show w j=_ from rfl,vector_map,hne]
    rfl
  · intro j
    rw [show w j=_ from rfl,vector_map,hnj,graphPacked_entry,← CrossComplement.graph_ratio o]
    rfl

end
end Brent.Paper2.Nonlinear.MovingOddReducedCoefficientTransport
