import Brent.Paper2.Nonlinear.Agent60CrossRulingGraphBridge

/-! The graph constant vector already contains both physical axis
constant parts, in the original common-pivot packing. Derive the two
common-polynomial graph zeros from that vector and the archive binding,
rather than requiring independent graph evaluation hypotheses. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent60CrossRulingJet
open PhysicalSource CubicBalance SourceAffineBinding ActualCrossReduction
open Agent26CrossBoundary Agent35CrossComplement FirstJetPath ActualDonorCancellation
open PhysicalReference (rulingRatio)
open Agent58GraphConstant (crossConstant crossConstant_binding)
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem axisBlock_constant_zero_of_vector
    (b : GraphBase K) (p l m : K) (h g s : Fin 2)
    (hQ : (Q b).det≠0)
    (hz : ActualGenericCrossRows.actualVector b (diagonalInput b) l m h g=0) :
    constantPart (axisBlock b p l m h g s)=0 := by
  have hv : crossConstant b p l m h g=0 :=
    (crossConstant_binding b p l m h g hQ).trans hz
  ext i j
  let e : Fin 16 := ⟨4*i.val+j.val,by
    have hi := i.isLt
    have hj := j.isLt
    omega⟩
  have hdiv : e.val/4=i.val := by
    change (4*i.val+j.val)/4=i.val
    have hj := j.isLt
    omega
  have hmod : e.val%4=j.val := by
    change (4*i.val+j.val)%4=j.val
    have hj := j.isLt
    omega
  have hc := congrFun hv (column s (if s=0 then 0 else 1) e)
  simp only [crossConstant,pack_column,Pi.zero_apply,hdiv,hmod] at hc
  fin_cases s <;>
    simpa [constantPart,axisBlock,physicalAxisJet,fiveVector,
      CubicReduction.mapCoeff,jetFst_apply] using hc

theorem common_values_of_archive_and_constant {b : GraphBase K} {l m : K}
    (op : OpenChart b (diagonalInput b) l m) (h g : Fin 2)
    (hs : l+m= -cg b.physical) (hp : l*m= -b.A)
    (hz : ActualGenericCrossRows.actualVector b (diagonalInput b) l m h g=0)
    (hb : ArchiveAxisBinding b l m h g) :
    (actualCommonPoly b h g (CrossPolynomialOperator.other g)).map
        (Polynomial.evalRingHom l)=0 ∧
    (actualCommonPoly b h g (CrossPolynomialOperator.other g)).map
        (Polynomial.evalRingHom m)=0 := by
  have hea : (actualAxisData b h g (CrossPolynomialOperator.other g)).ea+
      rulingRatio b*(actualAxisData b h g (CrossPolynomialOperator.other g)).ec=0 :=
    actual_boundary_ratio b op.graph op.donor op.ruling op.p0
  have haxis (s : Fin 2) :
      (axisBlock b (rulingRatio b) l m h g s).map jetFst=0 :=
    axisBlock_constant_zero_of_vector b (rulingRatio b) l m h g s op.Qunit hz
  have hgauge (s : Fin 2) : (gaugedAxis b l m h g s).map jetFst=0 := by
    simp only [gaugedAxis,Matrix.map_mul,jetFst_dj,haxis,mul_zero,zero_mul]
  have hL : (physicalCommonJet b h g l m).map jetFst=0 := by
    rw [physical_common_mobius b h g l m op.distinct hs hp hea]
    change (movingDen (rulingRatio b) l m • archiveJet b h g l m).map jetFst=0
    rw [hb.1]
    simp only [Matrix.map_smul,hgauge,smul_zero]
  have hM : (physicalCommonJet b h g m l).map jetFst=0 := by
    rw [physical_common_mobius b h g m l op.distinct.symm
      (by simpa [add_comm] using hs) (by simpa [mul_comm] using hp) hea]
    change (movingDen (rulingRatio b) m l • archiveJet b h g m l).map jetFst=0
    rw [hb.2]
    simp only [Matrix.map_smul,hgauge,smul_zero]
  constructor
  · ext i j
    rw [← physicalCommonJet_fst b h g l m i j]
    exact congrFun (congrFun hL i) j
  · ext i j
    rw [← physicalCommonJet_fst b h g m l i j]
    exact congrFun (congrFun hM i) j

/-- All sixteen weighted ruling rows, with the two graph evaluations,
Vieta relations, and both root denominators derived rather than supplied.
Only the actual graph constant vector and physical dual binding remain. -/
theorem ruling_rows_of_constant_and_archive {b : GraphBase K} {l m : K}
    (op : OpenChart b (diagonalInput b) l m) (h g : Fin 2)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (hz : ActualGenericCrossRows.actualVector b (diagonalInput b) l m h g=0)
    (hb : ArchiveAxisBinding b l m h g) :
    ∀ c d : K, ∀ i : Fin 16,
      (∑ j,CrossPolynomialOperator.row
        (CrossPolynomialOperator.physicalData b l m) g c d (rulingIndex i) j *
        actualDerivativeVector b (rulingRatio b) l m h g j)=0 := by
  have hs : l+m= -cg b.physical := by
    simpa only [diagonalInput,Input.u,zero_mul,sub_zero] using op.sum
  have hp : l*m= -b.A := by
    simpa only [diagonalInput,Input.u,zero_mul,zero_sub] using op.prod
  obtain ⟨hDl,hDm⟩ := ruling_denominators_of_mobius
    (rulingRatio b) (cg b.physical) b.A l m hs hp op.mobius
  obtain ⟨h0,h1⟩ := common_values_of_archive_and_constant op h g hs hp hz hb
  exact ruling_rows_of_archive_binding op h g hs hp hDl hDm hR hO h0 h1 hb

end

section ActualGraph
open Agent27RankGraph Agent31GraphRankLocal
open Agent31GraphRankPhysical (physicalBase)
open Agent57GraphAxis (physical_graph_chart physical_graph_receiver physical_graph_omega
  physical_graph_sum physical_graph_prod)
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _

/-- Replacement graph consumer outside the protected GraphBridge module.
No independent graph-value or open-chart premises survive. -/
theorem actual_graph_ruling_divisibility_of_constant
    (h g : Fin 2)
    (hz : ActualGenericCrossRows.actualVector (physicalBase o)
      (diagonalInput (physicalBase o)) (graphRoot o) (graphOther o) h g=0)
    (hb : ArchiveAxisBinding (physicalBase o) (graphRoot o) (graphOther o) h g)
    (i : Fin 16) :
    CrossPolynomialOperator.polyCubic
      (CrossPolynomialOperator.physicalData (physicalBase o) (graphRoot o) (graphOther o)) ∣
    ∑ j : Fin 160,Agent31GraphRankElimination.crossDerivative o h g j •
      CrossPolynomialOperator.polyRow
        (CrossPolynomialOperator.physicalData (physicalBase o) (graphRoot o) (graphOther o))
        g (rulingIndex i) j := by
  have op : OpenChart (physicalBase o) (diagonalInput (physicalBase o))
      (graphRoot o) (graphOther o) :=
    physical_graph_chart o 0 (physicalBase o).A⁻¹
  have hr := ruling_rows_of_constant_and_archive op h g
    (physical_graph_receiver o) (physical_graph_omega o) hz hb 0 0 i
  apply Agent58GraphConstant.cross_constant_divisibility _ g _ (rulingIndex i)
    (by simp [rulingIndex])
  rw [Agent31GraphRankElimination.crossDerivative,← agent54_graph_ratio o]
  exact hr

end ActualGraph
end Brent.Paper2.Nonlinear.Receiving.Agent60CrossRulingJet
