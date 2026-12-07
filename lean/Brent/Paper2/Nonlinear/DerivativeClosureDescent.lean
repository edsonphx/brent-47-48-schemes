import Brent.Paper2.Nonlinear.DerivativeClosureRank

/-! The archive binding already supplies the scalar and matrix
normalization required by either odd-slice fixed-field descent. -/
namespace Brent.Paper2.Nonlinear.Receiving.DerivativeClosure
open PhysicalSource FirstJetPath CrossBoundary ActualCrossReduction
open ActualDonorCancellation CubicBalance SourceAffineBinding
open CrossComplement CrossRulingJet CrossRigidity
open SingleAxisJet
open PhysicalReference (rulingRatio)
open RankGraph GraphRankLocal
open GraphRankPhysical (physicalBase graphA_binding graphCg_binding)
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _

/-- The original moving denominator and shifted determinant give one
normalization family for both odd slices. The archive identity binds the
entire first jet, with no cancellation of its derivative. -/
theorem graph_archive_normalization
    (op : OpenChart (physicalBase o) (diagonalInput (physicalBase o))
      (graphRoot o) (graphOther o))
    (hO : (Om (physicalBase o).physical).det≠0) :
    ∃ f : Fin 2 → DualNumber (L o), (∀ g, (f g).fst≠0) ∧
      ∀ h g : Fin 2, ArchiveAxisBinding (physicalBase o)
        (graphRoot o) (graphOther o) h g →
        leftCommonJet o h g =
          f g • (dj (block (Om (physicalBase o).physical) g) 0 *
            axisJetBlock (physicalBase o) (GraphRankJet.p o)
              (graphRoot o) (graphOther o) h g *
            dj (block (fixedGauge (physicalBase o)) (CrossPolynomialOperator.other g)) 0) := by
  let b := physicalBase o
  let l := graphRoot o
  let m := graphOther o
  let p := rulingRatio b
  let f : Fin 2 → DualNumber (L o) :=
    fun g => movingDen p l m*movingShiftDet b p l m g
  have hs : l+m= -cg b.physical := by
    rw [← graphCg_binding o]
    exact RankGraph.graph_sum o
  have hp : l*m= -b.A := by
    rw [← graphA_binding o]
    exact RankGraph.graph_product o
  have hD : 1+p*l≠0 := by
    change 1+rulingRatio (physicalBase o)*graphRoot o≠0
    rw [graph_ratio o]
    exact GraphRankJet.left_den_ne o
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
  refine ⟨f,hf,?_⟩
  intro h g hArchive
  have hea : (actualAxisData b h g (CrossPolynomialOperator.other g)).ea+
      p*(actualAxisData b h g (CrossPolynomialOperator.other g)).ec=0 :=
    actual_boundary_ratio b op.graph op.donor op.ruling op.p0
  change physicalCommonJet b h g l m=
    f g • (dj (block (Om b.physical) g) 0 *
      axisJetBlock b (GraphRankJet.p o) l m h g *
      dj (block (fixedGauge b) (CrossPolynomialOperator.other g)) 0)
  rw [physical_common_mobius b h g l m op.distinct hs hp hea]
  change movingDen p l m • archiveJet b h g l m=_
  rw [hArchive.1,smul_smul]
  rw [← graph_ratio o] <;> rfl

theorem oddAxis_of_graph_derivative_and_archive (h : Fin 2)
    (op : OpenChart (physicalBase o) (diagonalInput (physicalBase o))
      (graphRoot o) (graphOther o))
    (hO : (Om (physicalBase o).physical).det≠0)
    (hCommonL : ∀ g : Fin 2, (actualCommonPoly (physicalBase o) h g
      (CrossPolynomialOperator.other g)).map (Polynomial.evalRingHom (graphRoot o))=0)
    (hCommonM : ∀ g : Fin 2, (actualCommonPoly (physicalBase o) h g
      (CrossPolynomialOperator.other g)).map (Polynomial.evalRingHom (graphOther o))=0)
    (hArchive : ∀ g : Fin 2,ArchiveAxisBinding (physicalBase o)
      (graphRoot o) (graphOther o) h g)
    (hRank : ∀ g : Fin 2,GraphRankElimination.crossDerivative o h g=0) :
    WeightedCyclicCompletion.OddAxis h := by
  obtain ⟨f,hf,hbind⟩ := graph_archive_normalization o op hO
  exact oddAxis_of_graph_rank_and_binding o h hCommonL hCommonM hRank f hf
    (fun g => hbind h g (hArchive g))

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
    (hRank : ∀ g : Fin 2,GraphRankElimination.crossDerivative o 0 g=0) :
    WeightedCyclicCompletion.SingleAxis :=
  oddAxis_of_graph_derivative_and_archive o 0 op hO
    hCommonL hCommonM hArchive hRank

end
end Brent.Paper2.Nonlinear.Receiving.DerivativeClosure
