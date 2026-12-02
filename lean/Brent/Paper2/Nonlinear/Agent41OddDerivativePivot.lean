import Brent.Paper2.Nonlinear.Agent31GraphRankPhysical
import Brent.Paper2.Nonlinear.Agent34PhysicalUnitsGraphPivot
import Brent.Paper2.Nonlinear.Agent32OddInteriorGraphPolynomial

/-! Bind the actual odd dual-number cubic pivot to the independently
constructed graph rank witness. Only nonvanishing is transferred from
the modular mark. All identities of the constant matrices are exact. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent41OddDerivative
open PhysicalSource FirstJetPath PhysicalReference
open Agent28OddJetClearing Agent28OddJetCoefficients
open Agent26CrossBoundary (jetFst)
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem reference_jet_value (b : GraphBase K) (p l m : K) :
    (refJet b p l m).map jetFst=refR b l := by
  rw [refJet,Worker14.r_jet,Agent26CrossBoundary.jetFst_dj]

theorem U_jet_value (b : GraphBase K) (p l m : K) :
    (Ujet b p l m).map jetFst=refU b l := by
  simp [Ujet,Linv,Worker17.inverseJet,Matrix.map_mul,
    ActualAffineInverse.Lfull,refU,cache_eq]

theorem rowDet_value (A B C : Mat (DualNumber K) 4)
    (r : Fin 4 → Fin 3) :
    jetFst (Agent28OddJetCoefficients.rowDet A B C r)=
      ActualCubic.rowDet (A.map jetFst) (B.map jetFst) (C.map jetFst) r := by
  unfold Agent28OddJetCoefficients.rowDet ActualCubic.rowDet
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
open Agent27RankGraph Agent31GraphRankLocal
open Agent31GraphRankPhysical (physicalBase)
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _

theorem graph_cubic_jet_pivot :
    (cubicJet (physicalBase o) (Agent31GraphRankJet.p o)
      (graphRoot o) (graphOther o)).ccd.fst≠0 := by
  have h := congrArg CubicReduction.Coeff.ccd
    (cubic_jet_value (physicalBase o) (Agent31GraphRankJet.p o)
      (graphRoot o) (graphOther o))
  change (cubicJet (physicalBase o) (Agent31GraphRankJet.p o)
    (graphRoot o) (graphOther o)).ccd.fst=
      (ActualCubic.chartCoeff (physicalBase o) (graphRoot o) (graphOther o)).ccd at h
  rw [h]
  have hr (x : L o) :
      Agent31GraphRankCross.refR o x=PhysicalReference.refR (physicalBase o) x :=
    congrArg CrossPolynomialOperator.Ref.r (Agent31GraphRankPhysical.actual_reference o x)
  have hu (x : L o) :
      Agent31GraphRankCross.refU o x=PhysicalReference.refU (physicalBase o) x :=
    congrArg CrossPolynomialOperator.Ref.u (Agent31GraphRankPhysical.actual_reference o x)
  have he : Agent34PhysicalUnitsGraphPivot.graphCCD o=
      (ActualCubic.chartCoeff (physicalBase o) (graphRoot o) (graphOther o)).ccd := by
    simp only [Agent34PhysicalUnitsGraphPivot.graphCCD,hr,hu,
      ActualCubic.chartCoeff,ActualCubic.chartConstant,ActualCubic.difference]
  rw [← he]
  exact Agent34PhysicalUnitsGraphPivot.graphCCD_ne o

theorem graph_cubic_jet_reciprocal :
    let q := cubicJet (physicalBase o) (Agent31GraphRankJet.p o)
      (graphRoot o) (graphOther o)
    q.ccd*pivotInv q=1 :=
  pivot_cancel _ (graph_cubic_jet_pivot o)

end ActualGraph
end Brent.Paper2.Nonlinear.Receiving.Agent41OddDerivative
