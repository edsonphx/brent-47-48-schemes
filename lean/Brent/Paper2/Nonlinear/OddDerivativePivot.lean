import Brent.Paper2.Nonlinear.GraphRankPhysical
import Brent.Paper2.Nonlinear.OrderedCoverPhysicalUnitsGraphPivot
import Brent.Paper2.Nonlinear.OddInteriorGraphPolynomial

/-! Bind the actual odd dual-number cubic pivot to the independently
constructed graph rank witness. Only nonvanishing is transferred from
the modular mark. All identities of the constant matrices are exact. -/
namespace Brent.Paper2.Nonlinear.Receiving.OddDerivative
open PhysicalSource FirstJetPath PhysicalReference
open OddJetClearing OddJetCoefficients
open CrossBoundary (jetFst)
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem reference_jet_value (b : GraphBase K) (p l m : K) :
    (refJet b p l m).map jetFst=refR b l := by
  rw [refJet,MovingPfaffianAdjugate.r_jet,CrossBoundary.jetFst_dj]

theorem U_jet_value (b : GraphBase K) (p l m : K) :
    (Ujet b p l m).map jetFst=refU b l := by
  simp [Ujet,Linv,MovingRootInverseJets.inverseJet,Matrix.map_mul,
    ActualAffineInverse.Lfull,refU,cache_eq]

theorem rowDet_value (A B C : Mat (DualNumber K) 4)
    (r : Fin 4 → Fin 3) :
    jetFst (OddJetCoefficients.rowDet A B C r)=
      ActualCubic.rowDet (A.map jetFst) (B.map jetFst) (C.map jetFst) r := by
  unfold OddJetCoefficients.rowDet ActualCubic.rowDet
  rw [CrossPolynomialOperator.map_det4]
  congr 1
  ext i j
  by_cases h0 : r i=0
  · simp [h0,Matrix.map_apply]
  · by_cases h1 : r i=1 <;> simp [h0,h1,Matrix.map_apply]

theorem coefficient_value (A B C : Mat (DualNumber K) 4) :
    CubicReduction.mapCoeff jetFst (detCoeff A B C)=
      ActualCubic.coeff (A.map jetFst) (B.map jetFst) (C.map jetFst) := by
  simp only [detCoeff,ActualCubic.coeff,CubicReduction.mapCoeff,
    map_add,rowDet_value]

theorem chartBlock_value (A : JM (K:=K)) (g : Fin 2) :
    (chartBlock A g).map jetFst=Receiving.block (A.map jetFst) g := by
  ext i j
  fin_cases g <;> fin_cases i <;> fin_cases j <;> rfl

theorem cubic_jet_value (b : GraphBase K) (p l m : K) :
    CubicReduction.mapCoeff jetFst (cubicJet b p l m)=
      ActualCubic.chartCoeff b l m := by
  have hsub (A B : JM (K:=K)) :
      (A-B).map jetFst=A.map jetFst-B.map jetFst := by
    ext i j
    simp [Matrix.map_apply,Matrix.sub_apply]
  have hneg (A : JM (K:=K)) :
      (-A).map jetFst=-(A.map jetFst) := by
    ext i j
    simp [Matrix.map_apply,Matrix.neg_apply]
  have hd (a b : CubicReduction.Coeff (DualNumber K)) :
      CubicReduction.mapCoeff jetFst (diff a b)=
        ActualCubic.difference (CubicReduction.mapCoeff jetFst a)
          (CubicReduction.mapCoeff jetFst b) := by
    cases a; cases b
    simp [diff,ActualCubic.difference,CubicReduction.mapCoeff]
  simp only [cubicJet,hd,coefficient_value,chartBlock_value,hsub,hneg,
    reference_jet_value,U_jet_value,ActualCubic.chartCoeff,ActualCubic.chartConstant]

end

section ActualGraph
open RankGraph GraphRankLocal
open GraphRankPhysical (physicalBase)
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _

theorem graph_cubic_jet_pivot :
    (cubicJet (physicalBase o) (GraphRankJet.p o)
      (graphRoot o) (graphOther o)).ccd.fst≠0 := by
  have h := congrArg CubicReduction.Coeff.ccd
    (cubic_jet_value (physicalBase o) (GraphRankJet.p o)
      (graphRoot o) (graphOther o))
  change (cubicJet (physicalBase o) (GraphRankJet.p o)
    (graphRoot o) (graphOther o)).ccd.fst=
      (ActualCubic.chartCoeff (physicalBase o) (graphRoot o) (graphOther o)).ccd at h
  rw [h]
  have hr (x : L o) :
      GraphRankCross.refR o x=PhysicalReference.refR (physicalBase o) x :=
    congrArg CrossPolynomialOperator.Ref.r (GraphRankPhysical.actual_reference o x)
  have hu (x : L o) :
      GraphRankCross.refU o x=PhysicalReference.refU (physicalBase o) x :=
    congrArg CrossPolynomialOperator.Ref.u (GraphRankPhysical.actual_reference o x)
  have he : OrderedCoverPhysicalUnitsGraphPivot.graphCCD o=
      (ActualCubic.chartCoeff (physicalBase o) (graphRoot o) (graphOther o)).ccd := by
    simp only [OrderedCoverPhysicalUnitsGraphPivot.graphCCD,hr,hu,
      ActualCubic.chartCoeff,ActualCubic.chartConstant,ActualCubic.difference]
  rw [← he]
  exact OrderedCoverPhysicalUnitsGraphPivot.graphCCD_ne o

theorem graph_cubic_jet_reciprocal :
    let q := cubicJet (physicalBase o) (GraphRankJet.p o)
      (graphRoot o) (graphOther o)
    q.ccd*pivotInv q=1 :=
  pivot_cancel _ (graph_cubic_jet_pivot o)

end ActualGraph
end Brent.Paper2.Nonlinear.Receiving.OddDerivative
