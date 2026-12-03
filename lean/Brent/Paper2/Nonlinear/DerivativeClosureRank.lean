import Brent.Paper2.Nonlinear.DerivativeClosureRows
import Brent.Paper2.Nonlinear.SingleAxisJetClosure

/-! The 96 original graph row templates. The interior rows are
derived in the actual moving quotient, and the weighted graph rank
witness is consumed without cancellation of the common weight. -/
namespace Brent.Paper2.Nonlinear.Receiving.DerivativeClosure
open PhysicalSource FirstJetPath CrossBoundary ActualCrossReduction
open CrossComplement CrossRulingJet SingleAxisJet
open CrossPolynomialOperator
open PhysicalReference (rulingRatio)
open scoped BigOperators
noncomputable section

section Constants
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem graph_slice_constant_coefficients (b : GraphBase K) (p l m : K) (h : Fin 2)
    (op : OpenChart b (diagonalInput b) l m)
    (hz : ∀ g : Fin 2,ActualGenericCrossRows.actualVector b
      (diagonalInput b) l m h g=0) :
    ∀ s i j,
      let n := movingReduced b p l m h s i j
      n.c.fst=0 ∧ n.d.fst=0 ∧ n.cc.fst=0 ∧ n.cd.fst=0 ∧ n.dd.fst=0 := by
  have hM := ActualGenericCrossRows.zero_of_packed op h hz
  intro s i j
  let n := movingReduced b p l m h s i j
  have hk (k : Fin 5) : fiveVector (CubicReduction.mapCoeff jetFst n) k=0 := by
    change fiveVector (CubicReduction.mapCoeff jetFst
      (movingReduced b p l m h s i j)) k=0
    rw [movingReduced_fst b p l m h s i j 0 b.A⁻¹ op.Qunit]
    have e := congrArg (fun M : M8 (K:=K) => M i j) (hM s k)
    fin_cases s <;>
      simpa [ActualGenericCrossRows.coefficients,leftMatrix,rightMatrix,diagonalInput]
        using e
  exact ⟨hk 0,hk 1,hk 2,hk 3,hk 4⟩

theorem graph_constant_coefficients (b : GraphBase K) (p l m : K)
    (op : OpenChart b (diagonalInput b) l m)
    (hz : ∀ g : Fin 2,ActualGenericCrossRows.actualVector b
      (diagonalInput b) l m 0 g=0) :
    ∀ s i j,
      let n := movingReduced b p l m 0 s i j
      n.c.fst=0 ∧ n.d.fst=0 ∧ n.cc.fst=0 ∧ n.cd.fst=0 ∧ n.dd.fst=0 :=
  graph_slice_constant_coefficients b p l m 0 op hz

end Constants

section Graph
open RankGraph GraphRankLocal
open GraphRankPhysical (physicalBase graphA_binding graphCg_binding)
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _

/-- Nonvanishing transfers through the certified local-ring lift.
There is no inference of formal vanishing from modular samples. -/
theorem graph_cubic_nonzero :
    polyCubic (physicalData (physicalBase o) (graphRoot o) (graphOther o))≠0 := by
  rw [← GraphRankPhysical.actual_cross_data o]
  obtain ⟨a,he,hm⟩ := GraphRankCross.lift_data o
  intro hz
  have hmap : MvPolynomial.map (embed o) (polyCubic a)=0 := by
    rw [RankCoefficient.map_poly_cubic,he,hz]
  have ha : polyCubic a=0 := by
    ext n
    apply embed_inj o
    have e := congrArg (MvPolynomial.coeff n) hmap
    simpa [MvPolynomial.coeff_map] using e
  have hr : MvPolynomial.map (residue o) (polyCubic a)=0 := by rw [ha,map_zero]
  have e := congrArg (MvPolynomial.eval (![1,0] : Fin 2 → CrossRuling.F)) hr
  rw [eval_polyCubic,hm,cubic_witness,map_zero] at e
  exact cubic_nonzero_witness o e

/-- All interior, ruling and diagonal templates are now assembled
in the exact original weighted 160-column graph rank system. -/
theorem graph_oddSlice_weighted_rows (h : Fin 2)
    (op : OpenChart (physicalBase o) (diagonalInput (physicalBase o))
      (graphRoot o) (graphOther o))
    (hR : (R (physicalBase o).physical 1).det≠0)
    (hO : (Om (physicalBase o).physical).det≠0)
    (hConst : ∀ g : Fin 2,ActualGenericCrossRows.actualVector (physicalBase o)
      (diagonalInput (physicalBase o)) (graphRoot o) (graphOther o) h g=0)
    (hDegree : ∀ s i j,
      let n := movingReduced (physicalBase o) (rulingRatio (physicalBase o))
        (graphRoot o) (graphOther o) h s i j
      n.ccc=0 ∧ n.ccd=0 ∧ n.cdd=0 ∧ n.ddd=0)
    (hDiag : ∀ s i j, (CubicReduction.eval
      (movingReduced (physicalBase o) (rulingRatio (physicalBase o))
        (graphRoot o) (graphOther o) h s i j)
      (diagonalChartJet (physicalBase o) (graphRoot o) (graphOther o))
      (diagonalChartJet (physicalBase o) (graphOther o) (graphRoot o))).snd=0)
    (hCommonL : ∀ g : Fin 2, (actualCommonPoly (physicalBase o) h g
      (other g)).map (Polynomial.evalRingHom (graphRoot o))=0)
    (hCommonM : ∀ g : Fin 2, (actualCommonPoly (physicalBase o) h g
      (other g)).map (Polynomial.evalRingHom (graphOther o))=0)
    (hArchive : ∀ g : Fin 2,ArchiveAxisBinding (physicalBase o)
      (graphRoot o) (graphOther o) h g)
    (g : Fin 2) (i : Fin 96) :
    polyCubic (physicalData (physicalBase o) (graphRoot o) (graphOther o)) ∣
      ∑ j : Fin 160, GraphRankElimination.crossDerivative o h g j •
        WeightedCrossRank.weightedRow
          (physicalData (physicalBase o) (graphRoot o) (graphOther o)) g i j := by
  let b := physicalBase o
  let l := graphRoot o
  let m := graphOther o
  let p := rulingRatio b
  let a := physicalData b l m
  have hs : l+m= -cg b.physical := by
    rw [← graphCg_binding o]
    exact RankGraph.graph_sum o
  have hp : l*m= -b.A := by
    rw [← graphA_binding o]
    exact RankGraph.graph_product o
  have h0 := packedOddSlice_constant_zero b p l m h g op.Qunit (hConst g)
  have hGraph := graph_slice_constant_coefficients b p l m h op hConst
  have hv : GraphRankElimination.crossDerivative o h g=
      actualDerivativeVector b p l m h g := by
    rw [GraphRankElimination.crossDerivative]
    change actualDerivativeVector b (GraphRankJet.p o) l m h g=_
    rw [← graph_ratio o]
  by_cases hi : i.val<48
  · let t : Fin 48 := ⟨i.val,hi⟩
    have ht : (⟨t.val,by have hh := t.isLt; omega⟩ : Fin 96)=i := by
      apply Fin.ext
      rfl
    have hrow := oddSlice_interior_weighted_divisibility op hR hO hs hp h hDegree g t
    rw [ht] at hrow
    rw [hv]
    exact oddSlice_weighted_derivative_divisibility b p l m h g i
      (graph_cubic_nonzero o) h0 hrow
  · apply weight_boundary
    by_cases hr : i.val<64
    · let t : Fin 16 := ⟨i.val-48,by omega⟩
      have ht : rulingIndex t=i := by
        apply Fin.ext
        simp [rulingIndex,t] <;> omega
      rw [← ht]
      exact actual_graph_ruling_divisibility o op hR hO h g
        (hCommonL g) (hCommonM g) (hArchive g) t
    · let s : Fin 2 := ⟨(i.val-64)/16,by have hh := i.isLt; omega⟩
      let t : Fin 16 := ⟨(i.val-64)%16,Nat.mod_lt _ (by decide)⟩
      have ht : diagonalIndex s t=i := by
        apply Fin.ext
        simp [diagonalIndex,s,t] <;> omega
      rw [← ht]
      apply GraphConstant.cross_constant_divisibility a g _ (diagonalIndex s t)
        (by simp [diagonalIndex])
      rw [hv]
      exact oddSlice_diagonal_row_from_reduced_tangent b l m 0 0 h g
        hDiag hGraph hDegree s t

/-- Consume the same weighted rows with the original graph rank certificate. -/
theorem graph_oddSlice_derivative_zero (h : Fin 2)
    (op : OpenChart (physicalBase o) (diagonalInput (physicalBase o))
      (graphRoot o) (graphOther o))
    (hR : (R (physicalBase o).physical 1).det≠0)
    (hO : (Om (physicalBase o).physical).det≠0)
    (hConst : ∀ g : Fin 2,ActualGenericCrossRows.actualVector (physicalBase o)
      (diagonalInput (physicalBase o)) (graphRoot o) (graphOther o) h g=0)
    (hDegree : ∀ s i j,
      let n := movingReduced (physicalBase o) (rulingRatio (physicalBase o))
        (graphRoot o) (graphOther o) h s i j
      n.ccc=0 ∧ n.ccd=0 ∧ n.cdd=0 ∧ n.ddd=0)
    (hDiag : ∀ s i j, (CubicReduction.eval
      (movingReduced (physicalBase o) (rulingRatio (physicalBase o))
        (graphRoot o) (graphOther o) h s i j)
      (diagonalChartJet (physicalBase o) (graphRoot o) (graphOther o))
      (diagonalChartJet (physicalBase o) (graphOther o) (graphRoot o))).snd=0)
    (hCommonL : ∀ g : Fin 2, (actualCommonPoly (physicalBase o) h g
      (other g)).map (Polynomial.evalRingHom (graphRoot o))=0)
    (hCommonM : ∀ g : Fin 2, (actualCommonPoly (physicalBase o) h g
      (other g)).map (Polynomial.evalRingHom (graphOther o))=0)
    (hArchive : ∀ g : Fin 2,ArchiveAxisBinding (physicalBase o)
      (graphRoot o) (graphOther o) h g)
    (g : Fin 2) :
    GraphRankElimination.crossDerivative o h g=0 := by
  apply GraphRankCross.graph_cross_weighted_kernel o g
  rw [GraphRankPhysical.actual_cross_data]
  exact graph_oddSlice_weighted_rows o h op hR hO hConst hDegree hDiag
    hCommonL hCommonM hArchive g

theorem graph_first_derivative_zero
    (op : OpenChart (physicalBase o) (diagonalInput (physicalBase o))
      (graphRoot o) (graphOther o))
    (hR : (R (physicalBase o).physical 1).det≠0)
    (hO : (Om (physicalBase o).physical).det≠0)
    (hConst : ∀ g : Fin 2,ActualGenericCrossRows.actualVector (physicalBase o)
      (diagonalInput (physicalBase o)) (graphRoot o) (graphOther o) 0 g=0)
    (hDegree : ∀ s i j,
      let n := movingReduced (physicalBase o) (rulingRatio (physicalBase o))
        (graphRoot o) (graphOther o) 0 s i j
      n.ccc=0 ∧ n.ccd=0 ∧ n.cdd=0 ∧ n.ddd=0)
    (hDiagC : CubicReduction.eval
      (movingCubic (physicalBase o) (rulingRatio (physicalBase o))
        (graphRoot o) (graphOther o))
      (diagonalChartJet (physicalBase o) (graphRoot o) (graphOther o))
      (diagonalChartJet (physicalBase o) (graphOther o) (graphRoot o))=0)
    (hDiagRaw : ∀ s i j, (CubicReduction.eval
      (movingRaw (physicalBase o) (rulingRatio (physicalBase o))
        (graphRoot o) (graphOther o) 0 s i j)
      (diagonalChartJet (physicalBase o) (graphRoot o) (graphOther o))
      (diagonalChartJet (physicalBase o) (graphOther o) (graphRoot o))).snd=0)
    (hCommonL : ∀ g : Fin 2, (actualCommonPoly (physicalBase o) 0 g
      (other g)).map (Polynomial.evalRingHom (graphRoot o))=0)
    (hCommonM : ∀ g : Fin 2, (actualCommonPoly (physicalBase o) 0 g
      (other g)).map (Polynomial.evalRingHom (graphOther o))=0)
    (hArchive : ∀ g : Fin 2,ArchiveAxisBinding (physicalBase o)
      (graphRoot o) (graphOther o) 0 g)
    (g : Fin 2) :
    GraphRankElimination.crossDerivative o 0 g=0 := by
  apply graph_oddSlice_derivative_zero o 0 op hR hO hConst hDegree
    ?_ hCommonL hCommonM hArchive g
  intro s i j
  change (CubicReduction.eval (reduceJet
    (movingRaw (physicalBase o) (rulingRatio (physicalBase o))
      (graphRoot o) (graphOther o) 0 s i j)
    (movingCubic (physicalBase o) (rulingRatio (physicalBase o))
      (graphRoot o) (graphOther o)))
    (diagonalChartJet (physicalBase o) (graphRoot o) (graphOther o))
    (diagonalChartJet (physicalBase o) (graphOther o) (graphRoot o))).snd=0
  rw [reduceJet_on_cubic _ _ _ _ hDiagC]
  exact hDiagRaw s i j

end Graph
end
end Brent.Paper2.Nonlinear.Receiving.DerivativeClosure
