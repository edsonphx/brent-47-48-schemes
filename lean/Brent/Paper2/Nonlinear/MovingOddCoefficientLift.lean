import Brent.Paper2.Nonlinear.PfaffianReferenceJetTransport
import Brent.Paper2.Nonlinear.MovingReducedCoefficientTransport
import Brent.Paper2.Nonlinear.OddJetSlotBinding

/-! One regular lift of every original odd remainder coefficient
simultaneously gives its characteristic-zero generic value and its
entire moving graph jet. The two charts retain the same cubic pivot. -/
namespace Brent.Paper2.Nonlinear.Receiving.MovingOddCoefficientLift
open PhysicalSource FirstJetPath CrossBoundary ActualNumerators
open MovingReferenceTransport ModularRegularAt PfaffianReferenceJetTransport
open OddJetClearing OddJetCoefficients OddInterior
open RankSource RankGraph GraphRankLocal (L)
open GraphRankPhysical (physicalBase)
open RegularOrderedRootJet (localJet)
open PhysicalReference (rulingRatio)
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
local instance : DecidableEq RankSource.K := Classical.decEq _
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _
local notation "b" => physicalBase o
local notation "p" => rulingRatio (physicalBase o)
local notation "l" => graphRoot o
local notation "m" => graphOther o

theorem inverse_affine_lift (ch : Fin 2) :
    ∃ A : Fin 3 → Matrix (Fin 8) (Fin 8) (Local o),
      (∀ k,(A k).map (emb o)=FinalRemainder.inverseSlots base firstRoot secondRoot ch k) ∧
      (∀ k,(A k).map (localJet o)=inverseAffineJet b p l m ch k) := by
  let C := ctx o
  let f := localJet o
  obtain ⟨JL,hJLe,_⟩ := matrix_lift C (RankReference.left_regular o).j0
  obtain ⟨VL,hVLe,_⟩ := matrix_lift C (RankReference.left_regular o).j1
  obtain ⟨JR,hJRe,_⟩ := matrix_lift C (RankReference.right_regular o).j0
  obtain ⟨VR,hVRe,_⟩ := matrix_lift C (RankReference.right_regular o).j1
  have hJLj : JL.map f=J0jet b l (rootDot p l m) := by
    rw [(actual_left o).1,← transportMatrix_of_lift C f
      (RankReference.left_regular o).j0 JL hJLe]
    exact (actual_inverse_pair o).1
  have hVLj : VL.map f=J1jet b l (rootDot p l m) := by
    rw [(actual_left o).2,← transportMatrix_of_lift C f
      (RankReference.left_regular o).j1 VL hVLe]
    exact (actual_inverse_slope_pair o).1
  have hJRj : JR.map f=J0jet b m (rootDot p m l) := by
    rw [(actual_right o).1,← transportMatrix_of_lift C f
      (RankReference.right_regular o).j0 JR hJRe]
    exact (actual_inverse_pair o).2
  have hVRj : VR.map f=J1jet b m (rootDot p m l) := by
    rw [(actual_right o).2,← transportMatrix_of_lift C f
      (RankReference.right_regular o).j1 VR hVRe]
    exact (actual_inverse_slope_pair o).2
  refine ⟨if ch=0 then ![JL,VL,0] else ![JR,0,VR],?_,?_⟩
  · intro k
    fin_cases ch <;> fin_cases k <;>
      simp [FinalRemainder.inverseSlots,inverseAffine,hJLe,hVLe,hJRe,hVRe]
  · intro k
    fin_cases ch <;> fin_cases k <;>
      simp [inverseAffineJet,hJLj,hVLj,hJRj,hVRj,
        MovingRulingRootJets.velocity,ActualDonorCancellation.rulingD,rootDot] at *

theorem raw_coefficient_lift (ch : Fin 2) (i j : Fin 8) :
    ∃ n : CubicReduction.Coeff (Local o),
      CubicReduction.mapCoeff (emb o) n=
        FinalRemainder.unreduced base (OrderedCoverPhysicalUnits.orderedInput 0 0)
          firstRoot secondRoot ch i j ∧
      CubicReduction.mapCoeff (localJet o) n=oddCoeffJet b p l m ch i j := by
  obtain ⟨A,hAe,hAj⟩ := odd_affine_lift o 0
  obtain ⟨B,hBe,hBj⟩ := odd_affine_lift o 1
  obtain ⟨J,hJe,hJj⟩ := inverse_affine_lift o ch
  refine ⟨ringComm A J B i j,?_,?_⟩
  · rw [ringComm_map]
    simp only [hAe,hBe,hJe]
    rfl
  · rw [ringComm_map]
    simp only [hAj,hBj,hJj]
    rw [OddJetSlotBinding.moving_affine_binding b p l m (GraphRankLocal.distinct o) 0,
      OddJetSlotBinding.moving_affine_binding b p l m (GraphRankLocal.distinct o) 1]
    rfl

/-- The reciprocal tangent of the original mixed pivot is part of
the same lift; it is never frozen at its constant value. -/
theorem reduced_coefficient_lift (ch : Fin 2) (i j : Fin 8) :
    ∃ n : CubicReduction.Coeff (Local o),
      CubicReduction.mapCoeff (emb o) n=
        FinalRemainder.reduced base (OrderedCoverPhysicalUnits.orderedInput 0 0)
          firstRoot secondRoot ch i j ∧
      CubicReduction.mapCoeff (localJet o) n=actualReduced b p l m ch i j := by
  let C := ctx o
  let f := localJet o
  obtain ⟨n,hne,hnj⟩ := raw_coefficient_lift o ch i j
  obtain ⟨q,hqe,hqj⟩ := MovingCubicIdentity.cubic_regular_lift o
  rw [← cubicJet_moving] at hqj
  let hc := OrderedCoverPhysicalUnits.chart_ccd_regular o
  let hi := ModularRegularAt.inv C hc (OrderedCoverPhysicalUnits.ccd_mark_nonzero o)
  let qi := lift C hi
  have hqi : emb o qi=(ActualCubic.chartCoeff base firstRoot secondRoot).ccd⁻¹ :=
    lift_emb C hi
  have hcjet : transport C f hc=(cubicJet b p l m).ccd := by
    rw [transport_of_lift C f hc q.ccd (congrArg CubicReduction.Coeff.ccd hqe)]
    exact congrArg CubicReduction.Coeff.ccd hqj
  have hQ : (cubicJet b p l m).ccd.fst≠0 := by
    rw [CrossComplement.graph_ratio o]
    exact OddDerivative.graph_cubic_jet_pivot o
  have hqij : f qi=pivotInv (cubicJet b p l m) := by
    change transport C f hi=_
    apply transport_inv_eq C f hc (OrderedCoverPhysicalUnits.ccd_mark_nonzero o)
    rw [hcjet]
    exact pivot_cancel _ hQ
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
      ((CubicReduction.mapCoeff f n).ccd*pivotInv (cubicJet b p l m))=_
    rw [hnj,hqj]
    rfl

theorem vector_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (n : CubicReduction.Coeff R) (ch : Nat) (k : Fin 7) :
    f (CubicReduction.vector n ch k)=
      CubicReduction.vector (CubicReduction.mapCoeff f n) ch k := by
  fin_cases k <;> simp [CubicReduction.vector,CubicReduction.mapCoeff]
  all_goals split_ifs <;> rfl

/-- Exact archived packing of the common regular coefficient lift. -/
theorem packed_lift :
    ∃ v : Fin 448 → Local o,
      (∀ t,emb o (v t)=FinalRemainder.packed base
        (OrderedCoverPhysicalUnits.orderedInput 0 0) firstRoot secondRoot t) ∧
      (∀ t,localJet o (v t)=graphPacked b p l m t) := by
  choose n hne hnj using reduced_coefficient_lift o
  let v : Fin 448 → Local o := fun t =>
    CubicReduction.vector
      (n (Fin.ofNat 2 (t.val/112))
        (physIndex (Fin.ofNat 2 (t.val/224)) (Fin.ofNat 4 (t.val/4)))
        (physIndex (Fin.ofNat 2 (t.val/224)) (Fin.ofNat 4 t.val)))
      (Fin.ofNat 2 (t.val/112)).val (Fin.ofNat 7 (t.val/16))
  refine ⟨v,?_,?_⟩
  · intro t
    rw [show v t=CubicReduction.vector _ _ _ from rfl,vector_map,hne]
    rfl
  · intro t
    rw [show v t=CubicReduction.vector _ _ _ from rfl,vector_map,hnj,
      graphPacked_entry]
    rfl

end
end Brent.Paper2.Nonlinear.Receiving.MovingOddCoefficientLift
