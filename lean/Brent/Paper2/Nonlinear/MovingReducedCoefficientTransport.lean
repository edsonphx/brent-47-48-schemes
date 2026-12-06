import Brent.Paper2.Nonlinear.MovingCrossMixedDegree

/-! Transport the original common-pivot reduction, including the
reciprocal derivative of its c²d coefficient. The resulting axis lift
uses the same pivot for both charts. -/
namespace Brent.Paper2.Nonlinear.MovingReducedCoefficientTransport
open Receiving Receiving.FirstJetPath Receiving.CrossBoundary
open Receiving.ActualCrossReduction Receiving.CrossComplement
open RankSource RankGraph GraphRankLocal (L)
open GraphRankPhysical (physicalBase)
open RegularOrderedRootJet (localJet)
open MovingReferenceTransport ModularRegularAt
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
local instance : DecidableEq K := Classical.decEq _
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _

def genericReduced (h s : Fin 2) (i j : Fin 8) : CubicReduction.Coeff K :=
  if s=0 then leftReduced base (OrderedCoverPhysicalUnits.orderedInput 0 0)
    firstRoot secondRoot h i j
  else rightReduced base (OrderedCoverPhysicalUnits.orderedInput 0 0)
    firstRoot secondRoot h i j

/-- A lift of the full reduced coefficient object, not only of the
raw numerator or its constant graph value. -/
theorem reduced_coefficient_lift (h s : Fin 2) (i j : Fin 8) :
    ∃ n : CubicReduction.Coeff (Local o),
      CubicReduction.mapCoeff (emb o) n=genericReduced h s i j ∧
      CubicReduction.mapCoeff (localJet o) n=
        movingReduced (physicalBase o) (PhysicalReference.rulingRatio (physicalBase o))
          (graphRoot o) (graphOther o) h s i j := by
  let C := ctx o
  let f := localJet o
  obtain ⟨n,hne,hnj⟩ := raw_coefficient_lift o h s i j
  obtain ⟨q,hqe,hqj⟩ := MovingCubicIdentity.cubic_regular_lift o
  let hc := OrderedCoverPhysicalUnits.chart_ccd_regular o
  let hi := ModularRegularAt.inv C hc (OrderedCoverPhysicalUnits.ccd_mark_nonzero o)
  let qi := lift C hi
  have hqi : emb o qi=(ActualCubic.chartCoeff base firstRoot secondRoot).ccd⁻¹ :=
    lift_emb C hi
  let Q := movingCubic (physicalBase o) (PhysicalReference.rulingRatio (physicalBase o))
    (graphRoot o) (graphOther o)
  have hcjet : transport C f hc=Q.ccd := by
    rw [transport_of_lift C f hc q.ccd (congrArg CubicReduction.Coeff.ccd hqe)]
    exact congrArg CubicReduction.Coeff.ccd hqj
  have hQ : Q.ccd.fst≠0 := by
    have he := congrArg CubicReduction.Coeff.ccd
      (movingCubic_fst (physicalBase o) (PhysicalReference.rulingRatio (physicalBase o))
        (graphRoot o) (graphOther o))
    exact he.symm ▸ GraphPivot.graph_ccd_nonzero o
  have hqij : f qi=scalarJetInv Q.ccd.fst Q.ccd.snd := by
    change transport C f hi=_
    apply transport_inv_eq C f hc (OrderedCoverPhysicalUnits.ccd_mark_nonzero o)
    rw [hcjet]
    have he : Q.ccd=(⟨Q.ccd.fst,Q.ccd.snd⟩ : DualNumber (L o)) := by
      apply TrivSqZeroExt.ext <;> rfl
    conv_lhs => rw [he]
    exact scalarJetInv_mul _ _ hQ
  refine ⟨CubicReduction.subtractMultiple n q (n.ccd*qi),?_,?_⟩
  · rw [CubicReduction.map_reduction,map_mul,hqi]
    change CubicReduction.subtractMultiple (CubicReduction.mapCoeff (emb o) n)
      (CubicReduction.mapCoeff (emb o) q)
      ((CubicReduction.mapCoeff (emb o) n).ccd*
        (ActualCubic.chartCoeff base firstRoot secondRoot).ccd⁻¹)=_
    rw [hne,hqe]
    by_cases hs : s=0 <;>
      simp only [genericReduced,genericRaw,hs,if_true,if_false,
        leftReduced,rightReduced,CubicReduction.reduce,div_eq_mul_inv]
  · rw [CubicReduction.map_reduction,map_mul,hqij]
    change CubicReduction.subtractMultiple (CubicReduction.mapCoeff f n)
      (CubicReduction.mapCoeff f q)
      ((CubicReduction.mapCoeff f n).ccd*scalarJetInv Q.ccd.fst Q.ccd.snd)=_
    rw [hnj,hqj]
    rfl

def genericAxis (h s : Fin 2) : Matrix (Fin 8) (Fin 8) K :=
  if s=0 then leftMatrix base (OrderedCoverPhysicalUnits.orderedInput 0 0)
    firstRoot secondRoot h 0
  else rightMatrix base (OrderedCoverPhysicalUnits.orderedInput 0 0)
    firstRoot secondRoot h 1

/-- Both original pure-axis matrices admit their actual moving lift.
The right member is the original right reduction, with the left pivot. -/
theorem axis_lift (h s : Fin 2) :
    ∃ A : Matrix (Fin 8) (Fin 8) (Local o),
      A.map (emb o)=genericAxis h s ∧
      A.map (localJet o)=physicalAxisJet (physicalBase o)
        (PhysicalReference.rulingRatio (physicalBase o))
        (graphRoot o) (graphOther o) h s := by
  choose n hne hnj using reduced_coefficient_lift o h s
  refine ⟨fun i j => if s=0 then (n i j).c else (n i j).d,?_,?_⟩
  · apply Matrix.ext
    intro i j
    by_cases hs : s=0
    · simpa only [Matrix.map_apply,genericAxis,genericReduced,hs,if_true,
        leftMatrix,fiveVector,Matrix.cons_val_zero] using
        congrArg CubicReduction.Coeff.c (hne i j)
    · simpa only [Matrix.map_apply,genericAxis,genericReduced,hs,if_false,
        rightMatrix,fiveVector,Matrix.cons_val_one] using
        congrArg CubicReduction.Coeff.d (hne i j)
  · apply Matrix.ext
    intro i j
    by_cases hs : s=0
    · simpa only [Matrix.map_apply,physicalAxisJet,hs,if_true] using
        congrArg CubicReduction.Coeff.c (hnj i j)
    · simpa only [Matrix.map_apply,physicalAxisJet,hs,if_false] using
        congrArg CubicReduction.Coeff.d (hnj i j)

end
end Brent.Paper2.Nonlinear.MovingReducedCoefficientTransport
