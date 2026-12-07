import Brent.Paper2.Nonlinear.GraphPhysicalFirstJet
import Brent.Paper2.Nonlinear.DiagonalDeterminantJet
import Brent.Paper2.Nonlinear.DiagonalClosureVertex
import Brent.Paper2.Nonlinear.JetSpectralCubic

/-! Exact determinant balance of the actual moving even pencil on
the selected graph component. The physical cross identities force
the two normalized diagonal velocities to agree. The trace selector
then balances every even pencil, including singular pencil values.
All coefficients and root velocities are the original physical ones. -/
namespace Brent.Paper2.Nonlinear.Receiving.GraphEvenPencilBalance
open scoped BigOperators
open PhysicalSource FirstJetPath CrossBoundary GraphClosure DiagonalClosure
open FirstJetTrace (scaledEvenDot evenDifference evenIndex)
open FirstJetNormalizedDiagonal (evenWeight normWeight)
open RankSource (anchor)
open RankGraph (graphRoot graphOther)
open GraphRankLocal (L)
open GraphRankPhysical (physicalBase)
open PhysicalReference (rulingRatio)
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
local instance : DecidableEq RankSource.K := Classical.decEq _
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _
local notation "b" => physicalBase o
local notation "p" => (physicalBase o).physical

/-- A nonzero original odd diagonal weight at every paired
coordinate. The finite residue calculation establishes only units. -/
theorem odd_entry_nonzero (i : Fin 4) : PhysicalSource.E p 2 i≠0 := by
  rw [physicalBase,GraphRankPhysical.physical_map,
    ← MarkedDescentNaturality.E_map]
  exact GraphAxis.mapped_ne (RankGraph.baseFieldMap o) _
    (OrderedCoverPhysicalUnits.generic_ne
      (RankPhysical.physical_regular o 0 2 i i).2
      (by fin_cases i <;> decide))

theorem normalized_even_diagonal_equal (i : Fin 4) :
    FirstJetCrossPhysical.evenNormDot b (rulingRatio b) 0 i i=
      FirstJetCrossPhysical.evenNormDot b (rulingRatio b) 1 i i := by
  have h := congrArg (fun M : M4 (K:=L o) => M i i)
    (GraphPhysicalFirstJet.actual_cross_jet o 0 0)
  simp only [FirstJetNormalizedDiagonal.evenDiag,FirstJetNormalizedDiagonal.Ndiag,
    Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.sub_apply] at h
  norm_num at h
  have hz : normWeight p 0 i*
      (FirstJetCrossPhysical.evenNormDot b (rulingRatio b) 0 i i-
        FirstJetCrossPhysical.evenNormDot b (rulingRatio b) 1 i i)=0 := by
    linear_combination h
  have hu : normWeight p 0 i≠0 :=
    div_ne_zero (odd_entry_nonzero o i) (GraphPhysicalFirstJet.E1_nonzero o i)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hu)

theorem even_difference_relation (i : Fin 4) :
    evenDifference (scaledEvenDot b (rulingRatio b) 0) i=
      evenWeight p i*evenDifference (scaledEvenDot b (rulingRatio b) 1) i := by
  have h := normalized_even_diagonal_equal o i
  rw [FirstJetCrossPhysical.evenNormDot_entry,
    FirstJetCrossPhysical.evenNormDot_entry] at h
  have h' := mul_right_cancel₀
    (inv_ne_zero (GraphPhysicalFirstJet.E1_nonzero o i)) h
  dsimp [FirstJetCrossPhysical.evenValue,evenDifference] at h' ⊢
  linear_combination h'

/-- Common rescaling of the physical derivatives preserves balance.
The two pencil coefficients may have independent nilpotent parts. -/
theorem diagonal_pencil_balance (r : L o) (a c : DualNumber (L o)) :
    SmallDet.det4
      (a • dj (Matrix.diagonal (PhysicalSource.E p 0))
          (r • CubicBalance.blockAt (scaledEvenDot b (rulingRatio b) 0) 0 0)+
       c • dj (Matrix.diagonal (PhysicalSource.E p 1))
          (r • CubicBalance.blockAt (scaledEvenDot b (rulingRatio b) 1) 0 0))=
    SmallDet.det4
      (a • dj (Matrix.diagonal (PhysicalSource.E p 0))
          (r • CubicBalance.blockAt (scaledEvenDot b (rulingRatio b) 0) 1 1)+
       c • dj (Matrix.diagonal (PhysicalSource.E p 1))
          (r • CubicBalance.blockAt (scaledEvenDot b (rulingRatio b) 1) 1 1)) := by
  apply DiagonalDeterminantJet.pencil_det4_eq
    (PhysicalSource.E p 0) (PhysicalSource.E p 1)
    (fun i => r*(evenDifference (scaledEvenDot b (rulingRatio b) 1) i/
      PhysicalSource.E p 1 i))
  · intro i
    simp only [Matrix.smul_apply,smul_eq_mul,← mul_sub]
    change r*evenDifference (scaledEvenDot b (rulingRatio b) 0) i=_
    rw [even_difference_relation o]
    unfold evenWeight
    ring
  · intro i
    simp only [Matrix.smul_apply,smul_eq_mul,← mul_sub]
    change r*evenDifference (scaledEvenDot b (rulingRatio b) 1) i=_
    field_simp [GraphPhysicalFirstJet.E1_nonzero o i]
    ring
  · rw [← Finset.mul_sum,
      FirstJetTrace.trace_selector b _ (GraphPhysicalFirstJet.physicalTraceM_nonzero o),
      mul_zero]

private theorem original_even_block (h g : Fin 2) :
    CubicBalance.blockAt (OriginalTotal.shiftFromPhysical p (evenIndex h)) g g=
      Matrix.diagonal (PhysicalSource.E p (evenIndex h)) := by
  ext i j
  fin_cases h <;> fin_cases g <;> fin_cases i <;> fin_cases j <;>
    norm_num [OriginalTotal.shiftFromPhysical,PhysicalSource.graded,PhysicalSource.diag,
      ActualDonorCompatibility.E_flip,evenIndex,CubicBalance.blockAt,
      Matrix.diagonal_apply,Fin.ofNat]

theorem vertex_even_block (h g : Fin 2) :
    CrossPolynomialOperator.block (vertexEven b h) g=
      dj (Matrix.diagonal (PhysicalSource.E p (evenIndex h)))
        ((EtaDivisionData.etaDen p)⁻¹ •
          CubicBalance.blockAt (scaledEvenDot b (rulingRatio b) h) g g) := by
  let op := GraphAxis.physical_graph_chart o 0 b.A⁻¹
  have hd := CubicBalance.donorRefUnit b op.graph.physical op.donor
  have hl : (ActualDonorDivision.Lrow b 1).det≠0 := by
    unfold ActualDonorDivision.Lrow
    rw [Matrix.det_mul,Matrix.det_transpose]
    exact mul_ne_zero (GraphAxis.physical_graph_receiver o)
      (GraphAxis.physical_graph_omega o)
  rw [vertexEven_archive b op.graph hd op.r hl op.Qunit
    (GraphAxis.graph_etaDen_nonzero o) op.p0]
  change dj (CubicBalance.blockAt
    (OriginalTotal.shiftFromPhysical p (evenIndex h)) g g) _=_
  rw [original_even_block]

/-- The full even vertex pencil has equal determinant jets in the
two parity blocks, with no determinant hypothesis on the pencil. -/
theorem vertex_pencil_balanced (a c : DualNumber (L o)) :
    JetSpectral.ringBalanced (a • vertexEven b 0+c • vertexEven b 1) := by
  unfold JetSpectral.ringBalanced
  have hb (g : Fin 2) :
      CrossPolynomialOperator.block (a • vertexEven b 0+c • vertexEven b 1) g=
        a • CrossPolynomialOperator.block (vertexEven b 0) g+
        c • CrossPolynomialOperator.block (vertexEven b 1) g := rfl
  rw [hb,hb,← SmallDet.det4_eq,← SmallDet.det4_eq]
  simp only [vertex_even_block,evenIndex]
  exact diagonal_pencil_balance o (EtaDivisionData.etaDen p)⁻¹ a c

/-- Undo the frozen even vertex frame using its actual inverse. -/
theorem evenOne_from_vertex :
    let V := (gauge b).V*(gauge b).J
    constantJet ((inv V) 1 0) • vertexEven b 0+
      constantJet ((inv V) 1 1) • vertexEven b 1=evenOne b := by
  let V := (gauge b).V*(gauge b).J
  have hi := inv_left V (GraphAxis.physical_graph_open o).evenFrame
  have h0 : (inv V) 1 0*V 0 0+(inv V) 1 1*V 1 0=0 := by
    simpa [Matrix.mul_apply,Fin.sum_univ_two] using
      congrArg (fun M : M2 (K:=L o) => M 1 0) hi
  have h1 : (inv V) 1 0*V 0 1+(inv V) 1 1*V 1 1=1 := by
    simpa [Matrix.mul_apply,Fin.sum_univ_two] using
      congrArg (fun M : M2 (K:=L o) => M 1 1) hi
  have hj0 : constantJet ((inv V) 1 0)*constantJet (V 0 0)+
      constantJet ((inv V) 1 1)*constantJet (V 1 0)=0 := by
    change RulingPolynomialJets.constHom _*RulingPolynomialJets.constHom _+
      RulingPolynomialJets.constHom _*RulingPolynomialJets.constHom _=0
    rw [← map_mul,← map_mul,← map_add,h0,map_zero]
  have hj1 : constantJet ((inv V) 1 0)*constantJet (V 0 1)+
      constantJet ((inv V) 1 1)*constantJet (V 1 1)=1 := by
    change RulingPolynomialJets.constHom _*RulingPolynomialJets.constHom _+
      RulingPolynomialJets.constHom _*RulingPolynomialJets.constHom _=1
    rw [← map_mul,← map_mul,← map_add,h1,map_one]
  change constantJet ((inv V) 1 0) •
      (constantJet (V 0 0) • evenZero b+constantJet (V 0 1) • evenOne b)+
    constantJet ((inv V) 1 1) •
      (constantJet (V 1 0) • evenZero b+constantJet (V 1 1) • evenOne b)=_
  calc
    _ = (constantJet ((inv V) 1 0)*constantJet (V 0 0)+
          constantJet ((inv V) 1 1)*constantJet (V 1 0)) • evenZero b+
        (constantJet ((inv V) 1 0)*constantJet (V 0 1)+
          constantJet ((inv V) 1 1)*constantJet (V 1 1)) • evenOne b := by module
    _ = _ := by rw [hj0,hj1,zero_smul,one_smul,zero_add]

theorem actual_evenOne_balanced : JetSpectral.ringBalanced (evenOne b) := by
  rw [← evenOne_from_vertex o]
  exact vertex_pencil_balanced o _ _

private theorem balanced_smul (a : DualNumber (L o)) (M : Jet8 (L o))
    (h : JetSpectral.ringBalanced M) : JetSpectral.ringBalanced (a • M) := by
  unfold JetSpectral.ringBalanced at *
  change (a • CrossPolynomialOperator.block M 0).det=
    (a • CrossPolynomialOperator.block M 1).det
  rw [Matrix.det_smul,Matrix.det_smul,h]

/-- The exact moving cubic vanishes at the physical diagonal jet.
This discharges its derivative as well as its constant value. -/
theorem actual_diagonal_cubic_zero :
    CubicReduction.eval (movingCubic b (rulingRatio b) (graphRoot o) (graphOther o))
      (diagonalChartJet b (graphRoot o) (graphOther o))
      (diagonalChartJet b (graphOther o) (graphRoot o))=0 := by
  let l := graphRoot o
  let m := graphOther o
  let op := GraphAxis.physical_graph_chart o 0 b.A⁻¹
  have hd := CubicBalance.donorRefUnit b op.graph.physical op.donor
  have hs := GraphAxis.physical_graph_sum o
  have hp := GraphAxis.physical_graph_prod o
  rw [← JetSpectral.moving_cubic_binding b op.graph.physical op.donor op.Qunit
    op.intertwiner (rulingRatio b) l m op.distinct hs hp op.gramL op.gramR]
  have hl : CrossPolynomialOperator.H
      (JetSpectral.movingData b (rulingRatio b) l m).left
      (diagonalChartJet b l m)=evenZero b+rootJet (rulingRatio b) l m • evenOne b :=
    diagonal_even_pencil b op.graph.physical l m op.distinct hs hp
      hd op.Qunit op.p0 op.gramL
  have hm : CrossPolynomialOperator.H
      (JetSpectral.movingData b (rulingRatio b) l m).right
      (diagonalChartJet b m l)=evenZero b+rootJet (rulingRatio b) m l • evenOne b :=
    diagonal_even_pencil b op.graph.physical m l op.distinct.symm
      (by simpa [add_comm] using hs) (by simpa [mul_comm] using hp)
      hd op.Qunit op.p0 op.gramR
  unfold CrossPolynomialOperator.cubic
  rw [hl,hm]
  have he : (evenZero b+rootJet (rulingRatio b) m l • evenOne b)-
      (evenZero b+rootJet (rulingRatio b) l m • evenOne b)=
      (rootJet (rulingRatio b) m l-rootJet (rulingRatio b) l m) • evenOne b := by
    rw [sub_smul]
    abel
  rw [he,SmallDet.det4_eq,SmallDet.det4_eq,sub_eq_zero]
  exact balanced_smul o _ _ (actual_evenOne_balanced o)

end
end Brent.Paper2.Nonlinear.Receiving.GraphEvenPencilBalance
