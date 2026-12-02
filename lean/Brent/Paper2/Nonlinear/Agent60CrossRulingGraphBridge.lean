import Brent.Paper2.Nonlinear.Agent60CrossRulingMobius
import Brent.Paper2.Nonlinear.Agent58GraphConstantCross
import Brent.Paper2.Nonlinear.Agent54CommonQuadraticGraphBridge

/-! The actual graph ruling rows are reduced to the unweighted
archive-to-axis identities. All scalar determinant transport, graph root
motion and polynomial row packing are performed here. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent60CrossRulingJet
open PhysicalSource CubicBalance SourceAffineBinding ActualCrossReduction
open Agent26CrossBoundary Agent35CrossComplement FirstJetPath ActualDonorCancellation
open PhysicalReference (rulingRatio)
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def archiveJet (b : GraphBase K) (h g : Fin 2) (x y : K) :=
  let a := actualAxisData b h g (CrossPolynomialOperator.other g)
  let Xj := rootJet (rulingRatio b) x y
  let Yj := rootJet (rulingRatio b) y x
  dualBilinear a Xj Yj+
    (constantJet a.ec-Xj*constantJet a.ea) • dualAdjQuadratic a Yj

def gaugedAxis (b : GraphBase K) (l m : K) (h g s : Fin 2) :=
  dj (block (Om b.physical) g) 0 *
    axisBlock b (rulingRatio b) l m h g s *
    dj (block (fixedGauge b) (CrossPolynomialOperator.other g)) 0

/-- Both identities must concern the original common-pivot reduction.
The right chart is not an independently reduced swapped numerator. -/
def ArchiveAxisBinding (b : GraphBase K) (l m : K) (h g : Fin 2) : Prop :=
  archiveJet b h g l m=
    movingShiftDet b (rulingRatio b) l m g • gaugedAxis b l m h g 0 ∧
  archiveJet b h g m l=
    movingShiftDet b (rulingRatio b) m l g • gaugedAxis b l m h g 1

theorem ruling_rows_of_archive_binding {b : GraphBase K} {v : Input K}
    {l m : K} (op : OpenChart b v l m) (h g : Fin 2)
    (hs : l+m= -cg b.physical) (hp : l*m= -b.A)
    (hDl : 1+rulingRatio b*l≠0) (hDm : 1+rulingRatio b*m≠0)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (h0 : (actualCommonPoly b h g (CrossPolynomialOperator.other g)).map
      (Polynomial.evalRingHom l)=0)
    (h1 : (actualCommonPoly b h g (CrossPolynomialOperator.other g)).map
      (Polynomial.evalRingHom m)=0)
    (hb : ArchiveAxisBinding b l m h g) :
    ∀ c d : K, ∀ i : Fin 16,
      (∑ j,CrossPolynomialOperator.row
        (CrossPolynomialOperator.physicalData b l m) g c d (rulingIndex i) j *
        actualDerivativeVector b (rulingRatio b) l m h g j)=0 := by
  have hea : (actualAxisData b h g (CrossPolynomialOperator.other g)).ea+
      rulingRatio b*(actualAxisData b h g (CrossPolynomialOperator.other g)).ec=0 :=
    actual_boundary_ratio b op.graph op.donor op.ruling op.p0
  have hL : physicalCommonJet b h g l m=
      (movingDen (rulingRatio b) l m*movingShiftDet b (rulingRatio b) l m g) •
      gaugedAxis b l m h g 0 := by
    rw [physical_common_mobius b h g l m op.distinct hs hp hea]
    change movingDen (rulingRatio b) l m • archiveJet b h g l m=_
    rw [hb.1,smul_smul]
  have hM : physicalCommonJet b h g m l=
      (movingDen (rulingRatio b) m l*movingShiftDet b (rulingRatio b) m l g) •
      gaugedAxis b l m h g 1 := by
    rw [physical_common_mobius b h g m l op.distinct.symm
      (by simpa [add_comm] using hs) (by simpa [mul_comm] using hp) hea]
    change movingDen (rulingRatio b) m l • archiveJet b h g m l=_
    rw [hb.2,smul_smul]
  have hd := donorRefUnit b op.graph.physical op.donor
  exact ruling_rows_of_dual_binding b l m h g op.distinct hs hp hDl hDm
    hR hO op.refL op.refR (reference_even b l) (reference_even b m) h0 h1
    (weight_actual_axis b op.graph.physical hd hO _ _ _ h g _ hL)
    (weight_actual_axis b op.graph.physical hd hO _ _ _ h g _ hM)

end

section ActualGraph
open Agent27RankGraph Agent31GraphRankLocal
open Agent31GraphRankPhysical (physicalBase graphA_binding graphCg_binding)
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _

/-- All sixteen actual graph ruling rows in the precise form required by
Agent31GraphRankElimination.actual_cross_derivative_zero. -/
theorem actual_graph_ruling_divisibility
    (op : OpenChart (physicalBase o) (diagonalInput (physicalBase o))
      (graphRoot o) (graphOther o))
    (hR : (R (physicalBase o).physical 1).det≠0)
    (hO : (Om (physicalBase o).physical).det≠0)
    (h g : Fin 2)
    (h0 : (actualCommonPoly (physicalBase o) h g
      (CrossPolynomialOperator.other g)).map
      (Polynomial.evalRingHom (graphRoot o))=0)
    (h1 : (actualCommonPoly (physicalBase o) h g
      (CrossPolynomialOperator.other g)).map
      (Polynomial.evalRingHom (graphOther o))=0)
    (hb : ArchiveAxisBinding (physicalBase o) (graphRoot o) (graphOther o) h g)
    (i : Fin 16) :
    CrossPolynomialOperator.polyCubic
      (CrossPolynomialOperator.physicalData (physicalBase o) (graphRoot o) (graphOther o)) ∣
    ∑ j : Fin 160,Agent31GraphRankElimination.crossDerivative o h g j •
      CrossPolynomialOperator.polyRow
        (CrossPolynomialOperator.physicalData (physicalBase o) (graphRoot o) (graphOther o))
        g (rulingIndex i) j := by
  have hs : graphRoot o+graphOther o= -cg (physicalBase o).physical := by
    rw [← graphCg_binding o]
    exact Agent27RankGraph.graph_sum o
  have hp : graphRoot o*graphOther o= -(physicalBase o).A := by
    rw [← graphA_binding o]
    exact Agent27RankGraph.graph_product o
  have hDl : 1+rulingRatio (physicalBase o)*graphRoot o≠0 := by
    rw [agent54_graph_ratio o]
    exact Agent31GraphRankJet.left_den_ne o
  have hDm : 1+rulingRatio (physicalBase o)*graphOther o≠0 := by
    rw [agent54_graph_ratio o]
    exact Agent31GraphRankJet.right_den_ne o
  have hr := ruling_rows_of_archive_binding op h g hs hp hDl hDm hR hO h0 h1 hb 0 0 i
  apply Agent58GraphConstant.cross_constant_divisibility _ g _ (rulingIndex i)
    (by simp [rulingIndex])
  rw [Agent31GraphRankElimination.crossDerivative,← agent54_graph_ratio o]
  exact hr

end ActualGraph
end Brent.Paper2.Nonlinear.Receiving.Agent60CrossRulingJet
