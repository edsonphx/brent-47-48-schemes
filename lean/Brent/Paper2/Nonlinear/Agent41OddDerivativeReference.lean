import Brent.Paper2.Nonlinear.Agent41OddDerivativePivot
import Brent.Paper2.Nonlinear.Agent31GraphRankElimination

/-! Constant reduction of the physical Pfaffian-normalized inverse
jets. These are exact source identities, not equality of modular
samples. In particular the 104 interior rows use the same reference
pencils and ordering as the archived derivative operator. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent41OddDerivative
open PhysicalSource PhysicalReference FirstJetPath
open ActualOddRulingDegree ActualAffineInverse SourceAffineBinding
open Agent28OddJetClearing Agent28OddJetCoefficients
open Agent26CrossBoundary (jetFst)
open Agent32OddInterior
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

private theorem smul_value (a : DualNumber K) (A : JM (K:=K)) :
    (a • A).map jetFst=a.fst • A.map jetFst := by
  ext i j
  change jetFst (a*A i j)=a.fst*jetFst (A i j)
  rw [map_mul] <;> rfl

private theorem sub_value (A B : JM (K:=K)) :
    (A-B).map jetFst=A.map jetFst-B.map jetFst := by
  ext i j
  simp [Matrix.map_apply,Matrix.sub_apply]

theorem L_jet_value (b : GraphBase K) (x v : K) :
    (Ljet b x v).map jetFst=Lfull b x := by
  rw [Ljet,Worker14.l_jet,Agent26CrossBoundary.jetFst_dj]

theorem G_jet_value (b : GraphBase K) (x v : K) :
    (Gjet b x v).map jetFst=padj (Gfull b x) := by
  rw [Gjet,Worker14.gram_adjugate_jet,Agent26CrossBoundary.jetFst_dj] <;> rfl

theorem J0_jet_value (b : GraphBase K) (u : UnitOpen b.physical)
    (x v : K) (hR : (refR b x).det≠0) (hL : (Lfull b x).det≠0) :
    (J0jet b x v).map jetFst=refJ0 b x := by
  have hp : pg b x≠0 := pfG_ne b x hR hL 0
  rw [J0jet,smul_value,Matrix.map_mul,G_jet_value,L_jet_value]
  change (pg b x)⁻¹ • (padj (Gfull b x)*Lfull b x)=refJ0 b x
  rw [← full_J0 b u x hR,smul_smul,inv_mul_cancel₀ hp,one_smul]

theorem J1_jet_value (b : GraphBase K) (u : UnitOpen b.physical)
    (x v : K) (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0)
    (hr : b.r≠0) (hR : (refR b x).det≠0) (hL : (Lfull b x).det≠0) :
    (J1jet b x v).map jetFst=refJ1 b x := by
  have hp : pg b x≠0 := pfG_ne b x hR hL 0
  rw [J1jet,smul_value,Matrix.map_mul,L_jet_value]
  change (pg b x)⁻¹ • (padj (weightedZ b)*Lfull b x)=refJ1 b x
  rw [← full_J1 b u x hd hc hr hR hL,smul_smul,inv_mul_cancel₀ hp,one_smul]

theorem graph_reference_value (b : GraphBase K) (u : UnitOpen b.physical)
    (p l m : K) (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0)
    (hr : b.r≠0) (hR : (refR b l).det≠0) (hL : (Lfull b l).det≠0) :
    (graphReference b p l m).map jetFst=CrossPolynomialOperator.physicalRef b l := by
  let v := Worker04.velocity p l m
  let A := Ujet b p l m*J0jet b l v
  let s := (⟨(2 : K)⁻¹,0⟩ : DualNumber K)*
    (∑ i : Fin 4,A (Fin.ofNat 8 i.val) (Fin.ofNat 8 i.val))
  have hA : A.map jetFst=refA b l := by
    rw [show A=Ujet b p l m*J0jet b l v by rfl,Matrix.map_mul,
      U_jet_value,J0_jet_value b u l v hR hL,refA,cache_eq]
  have hentry (i j : Fin 8) : jetFst (A i j)=refA b l i j :=
    congrArg (fun M : Matrix (Fin 8) (Fin 8) K => M i j) hA
  have hs : jetFst s=refS b l := by
    change jetFst ((⟨(2 : K)⁻¹,0⟩ : DualNumber K)*
      (∑ i : Fin 4,A (Fin.ofNat 8 i.val) (Fin.ofNat 8 i.val)))=_
    rw [map_mul,map_sum]
    simp only [hentry,Agent26CrossBoundary.jetFst_apply,refS]
    change (2 : K)⁻¹*(∑ i : Fin 4,refA b l (Fin.ofNat 8 i.val)
      (Fin.ofNat 8 i.val))=_
    rw [div_eq_mul_inv,mul_comm]
  have hb : jetFst ((s • A-A*A) 0 0)=refB b l := by
    have hh := congrArg (fun M : Matrix (Fin 8) (Fin 8) K => M 0 0)
      (show (s • A-A*A).map jetFst=refS b l • refA b l-refA b l*refA b l by
        rw [sub_value,smul_value,Matrix.map_mul,hA]
        change jetFst s • refA b l-refA b l*refA b l=_
        rw [hs])
    exact hh
  change CrossPolynomialOperator.Ref.mk ((refJet b p l m).map jetFst)
    ((Ujet b p l m).map jetFst) ((J0jet b l v).map jetFst)
    ((J1jet b l v).map jetFst) (jetFst s) (jetFst ((s • A-A*A) 0 0))=_
  rw [reference_jet_value,U_jet_value,J0_jet_value b u l v hR hL,
    J1_jet_value b u l v hd hc hr hR hL,hs,hb] <;> rfl

section Graph
open Agent27RankGraph Agent31GraphRankLocal
open Agent31GraphRankPhysical (physicalBase)
open Agent31GraphRankOdd (graphOddData)
open Agent31GraphRankOddOperator (sample polyRow row)
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _

theorem actual_graph_sample_value
    (u : UnitOpen (physicalBase o).physical)
    (hd : (D (physicalBase o).physical 1).det≠0)
    (hc : cgDen (physicalBase o).physical≠0) (hr : (physicalBase o).r≠0)
    (c d : L o) :
    graphSample jetFst (physicalBase o) (Agent31GraphRankJet.p o)
      (graphRoot o) (graphOther o) c d=sample (graphOddData o) c d := by
  have r (x : L o) : Agent31GraphRankCross.refR o x=refR (physicalBase o) x :=
    congrArg CrossPolynomialOperator.Ref.r (Agent31GraphRankPhysical.actual_reference o x)
  have hR : (refR (physicalBase o) (graphRoot o)).det≠0 := by
    rw [← r]
    exact Agent34PhysicalUnitsGraphPivot.graph_left_ref_ne o
  have hM : (refR (physicalBase o) (graphOther o)).det≠0 := by
    rw [← r]
    exact Agent34PhysicalUnitsGraphPivot.graph_right_ref_ne o
  have hL : (Lfull (physicalBase o) (graphRoot o)).det≠0 := by
    rw [Lfull,← r,← Agent31GraphRankPhysical.sourceOm_binding]
    exact Agent34PhysicalUnitsGraphPivot.graph_left_gram_ne o
  have hN : (Lfull (physicalBase o) (graphOther o)).det≠0 := by
    rw [Lfull,← r,← Agent31GraphRankPhysical.sourceOm_binding]
    exact Agent34PhysicalUnitsGraphPivot.graph_right_gram_ne o
  rw [graphSample,graph_reference_value _ u _ _ _ hd hc hr hR hL,
    graph_reference_value _ u _ _ _ hd hc hr hM hN]
  change _=interiorSample
    (CrossPolynomialOperator.H (Agent31GraphRankCross.reference o (graphRoot o)) c)
    (CrossPolynomialOperator.H (Agent31GraphRankCross.reference o (graphOther o)) d)
    (CrossPolynomialOperator.J (Agent31GraphRankCross.reference o (graphRoot o)) c)
    (CrossPolynomialOperator.J (Agent31GraphRankCross.reference o (graphOther o)) d)
    (CrossPolynomialOperator.q (Agent31GraphRankCross.reference o (graphOther o)) d) c d
  rw [Agent31GraphRankPhysical.actual_reference,Agent31GraphRankPhysical.actual_reference]

end Graph
end
end Brent.Paper2.Nonlinear.Receiving.Agent41OddDerivative
