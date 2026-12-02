import Brent.Paper2.Nonlinear.Agent104DerivativeClosureRank

/-! The archive binding already supplies the scalar and matrix
normalization required by first-slice fixed-field descent. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent104DerivativeClosure
open PhysicalSource FirstJetPath Agent26CrossBoundary ActualCrossReduction
open ActualDonorCancellation CubicBalance SourceAffineBinding
open Agent35CrossComplement Agent60CrossRulingJet Agent49CrossRigidity
open Agent71SingleAxisJet
open PhysicalReference (rulingRatio)
open Agent27RankGraph Agent31GraphRankLocal
open Agent31GraphRankPhysical (physicalBase graphA_binding graphCg_binding)
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _

theorem singleAxis_of_graph_derivative_and_archive
    (op : OpenChart (physicalBase o) (diagonalInput (physicalBase o))
      (graphRoot o) (graphOther o))
    (hO : (Om (physicalBase o).physical).det≠0)
    (hCommonL : ∀ g : Fin 2, (actualCommonPoly (physicalBase o) 0 g
      (CrossPolynomialOperator.other g)).map (Polynomial.evalRingHom (graphRoot o))=0)
    (hCommonM : ∀ g : Fin 2, (actualCommonPoly (physicalBase o) 0 g
      (CrossPolynomialOperator.other g)).map (Polynomial.evalRingHom (graphOther o))=0)
    (hArchive : ∀ g : Fin 2,ArchiveAxisBinding (physicalBase o)
      (graphRoot o) (graphOther o) 0 g)
    (hRank : ∀ g : Fin 2,Agent31GraphRankElimination.crossDerivative o 0 g=0) :
    Agent66Completion.SingleAxis := by
  let b := physicalBase o
  let l := graphRoot o
  let m := graphOther o
  let p := rulingRatio b
  let f : Fin 2 → DualNumber (L o) :=
    fun g => movingDen p l m*movingShiftDet b p l m g
  have hs : l+m= -cg b.physical := by
    rw [← graphCg_binding o]
    exact Agent27RankGraph.graph_sum o
  have hp : l*m= -b.A := by
    rw [← graphA_binding o]
    exact Agent27RankGraph.graph_product o
  have hD : 1+p*l≠0 := by
    change 1+rulingRatio (physicalBase o)*graphRoot o≠0
    rw [agent54_graph_ratio o]
    exact Agent31GraphRankJet.left_den_ne o
  have hd := donorRefUnit b op.graph.physical op.donor
  have hf (g : Fin 2) : (f g).fst≠0 := by
    have hdet : (movingDet b p l m g).fst≠0 := by
      rw [movingDet_fst,SmallDet.det4_eq]
      exact ActualMixedCubic.block_det_ne _
        (reference_even b l) op.refL g
    have hshift : (movingShiftDet b p l m g).fst≠0 := by
      intro hz
      rw [reference_det_jet b op.graph.physical hd hO p l m g] at hdet
      simp [TrivSqZeroExt.fst_mul,hz] at hdet
    change (movingDen p l m*movingShiftDet b p l m g).fst≠0
    rw [TrivSqZeroExt.fst_mul,movingDen_fst]
    exact mul_ne_zero hD hshift
  apply singleAxis_of_first_graph_rank_and_binding o hCommonL hCommonM hRank f hf
  intro g
  have hea : (actualAxisData b 0 g (CrossPolynomialOperator.other g)).ea+
      p*(actualAxisData b 0 g (CrossPolynomialOperator.other g)).ec=0 :=
    actual_boundary_ratio b op.graph op.donor op.ruling op.p0
  change physicalCommonJet b 0 g l m=
    f g • (dj (block (Om b.physical) g) 0 *
      axisJetBlock b (Agent31GraphRankJet.p o) l m 0 g *
      dj (block (fixedGauge b) (CrossPolynomialOperator.other g)) 0)
  rw [physical_common_mobius b 0 g l m op.distinct hs hp hea]
  change movingDen p l m • archiveJet b 0 g l m=_
  rw [(hArchive g).1,smul_smul]
  rw [← agent54_graph_ratio o] <;> rfl

end
end Brent.Paper2.Nonlinear.Receiving.Agent104DerivativeClosure
