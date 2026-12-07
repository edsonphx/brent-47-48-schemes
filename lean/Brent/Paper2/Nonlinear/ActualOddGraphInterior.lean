import Brent.Paper2.Nonlinear.ActualMovingOddBoundary
import Brent.Paper2.Nonlinear.OddInteriorGraphPolynomial

/-! The actual 104 odd interior equations on the whole moving cubic.
The affine inverse is transported in the regular ring with its complete
jet, and the two cross families already vanish in characteristic zero.
The tangent row is obtained by exact polynomial divisibility. -/
namespace Brent.Paper2.Nonlinear.Receiving.ActualOddGraphInterior
open scoped BigOperators
open PhysicalSource PhysicalReference FirstJetPath CrossBoundary
open OddInterior OddJetCoefficients
open CrossPolynomialOperator (H J q Ref)
open CrossProjectorBinding (Even8)
open MovingGraphCrossClosure PfaffianReferenceJetTransport
open RankGraph GraphRankLocal (L)
open GraphRankPhysical (physicalBase)
open GraphRankOdd (graphOddData)
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _
local notation "b" => physicalBase o
local notation "p" => GraphRankJet.p o
local notation "l" => graphRoot o
local notation "m" => graphOther o

theorem actual_odd_support (h : Fin 2) (k : Fin 3) :
    Odd8 (physicalOddAffine b p l m h k) := by
  let op := GraphAxis.physical_graph_chart o 0 b.A⁻¹
  rw [← OddJetSlotBinding.moving_affine_binding b p l m op.distinct h]
  exact DerivativeRepair.moving_odd_support b p l m
    (GraphAxis.physical_graph_donor o) op.Qunit h k

theorem actual_inverse_support (ch : Fin 2) (k : Fin 3) :
    Even8 (inverseAffineJet b p l m ch k) := by
  let op := GraphAxis.physical_graph_chart o 0 b.A⁻¹
  rw [← CrossComplement.graph_ratio o,actual_inverse_affine]
  fin_cases ch
  · exact (DerivativeRepair.moving_even_support b op.graph.physical
      (rulingRatio b) l m (GraphAxis.physical_graph_donor o)
      op.refL op.gramL false k).2
  · exact (DerivativeRepair.moving_even_support b op.graph.physical
      (rulingRatio b) m l (GraphAxis.physical_graph_donor o)
      op.refR op.gramR true k).2

section Target
variable {A : Type*} [CommRing A]

private theorem mapped_moving_reference
    (x dx : L o) (hR : (refR b x).det≠0)
    (hL : ((refR b x).transpose*Om b.physical).det≠0)
    (f : DualNumber (L o) →+* A) (c : A) :
    Even8 (H ((JetSpectral.movingRef b x dx).map f) c) ∧
    Even8 (J ((JetSpectral.movingRef b x dx).map f) c) ∧
    H ((JetSpectral.movingRef b x dx).map f) c*
      J ((JetSpectral.movingRef b x dx).map f) c=
      q ((JetSpectral.movingRef b x dx).map f) c •
        (1 : Matrix (Fin 8) (Fin 8) A) := by
  let op := GraphAxis.physical_graph_chart o 0 b.A⁻¹
  let ev := polynomialEval o f c 0
  have he := DerivativeClosure.mapped_reference ev b op.graph.physical x dx 0
    (GraphAxis.physical_graph_donor o) (ActualRulingRatio.cgDen_ne b op.graph)
    op.r hR hL
  dsimp only at he
  have hf : ev.comp (MvPolynomial.C : DualNumber (L o) →+*
      SingleAxisJet.JP (L o))=f := by
    ext a
    simp [ev,polynomialEval]
  rw [GraphBoundaryIdentities.ref_map_map,hf] at he
  have hc : ev (MvPolynomial.X 0)=c := by simp [ev,polynomialEval]
  rw [hc] at he
  exact ⟨he.1,he.2.1,he.2.2.1⟩

theorem actual_left_reference (f : DualNumber (L o) →+* A) (c : A) :
    Even8 (H ((graphReference b p l m).map f) c) ∧
    Even8 (J ((graphReference b p l m).map f) c) ∧
    H ((graphReference b p l m).map f) c*J ((graphReference b p l m).map f) c=
      q ((graphReference b p l m).map f) c •
        (1 : Matrix (Fin 8) (Fin 8) A) := by
  let op := GraphAxis.physical_graph_chart o 0 b.A⁻¹
  rw [← CrossComplement.graph_ratio o,actual_graph_reference_left]
  exact mapped_moving_reference o l (rootDot (rulingRatio b) l m)
    op.refL op.gramL f c

theorem actual_right_reference (f : DualNumber (L o) →+* A) (d : A) :
    Even8 (H ((graphReference b p m l).map f) d) ∧
    Even8 (J ((graphReference b p m l).map f) d) ∧
    H ((graphReference b p m l).map f) d*J ((graphReference b p m l).map f) d=
      q ((graphReference b p m l).map f) d •
        (1 : Matrix (Fin 8) (Fin 8) A) := by
  let op := GraphAxis.physical_graph_chart o 0 b.A⁻¹
  rw [← CrossComplement.graph_ratio o,actual_graph_reference_right]
  exact mapped_moving_reference o m (rootDot (rulingRatio b) m l)
    op.refR op.gramR f d

/-- Exact whole-cubic row identity over any commutative target ring,
including the nonreduced coordinate algebra of the moving cubic. -/
theorem actual_point_rows (f : DualNumber (L o) →+* A) (c d : A)
    (hz : CubicReduction.eval (CubicReduction.mapCoeff f (cubicJet b p l m)) c d=0) :
    (pointMatrix (graphSample f b p l m c d)).mulVec
      (fun j => f (graphPacked b p l m j))=0 := by
  have hc (h : Fin 2) := actual_cross_on_cubic o f c d
    (by rwa [CrossComplement.graph_ratio o]) h
  rw [CrossComplement.graph_ratio o] at hc
  exact graph_actual_point_rows f b p l m (OddDerivative.graph_cubic_jet_pivot o)
    (ActualMovingOddBoundary.actual_cubic_pure o).1
    (ActualMovingOddBoundary.actual_cubic_pure o).2
    (ActualMovingOddBoundary.actual_baseline o)
    (actual_odd_support o) (actual_inverse_support o) c d hz
    (actual_left_reference o f c).1 (actual_right_reference o f d).1
    (actual_right_reference o f d).2.2
    (fun h => (hc h).1) (fun h => (hc h).2)

/-- Naturality of the archived graph operator at the constant part.
The two formal chart coordinates remain arbitrary in the target. -/
theorem actual_sample_value (f : L o →+* A) (c d : A) :
    graphSample (f.comp jetFst) b p l m c d=
      GraphRankOddOperator.sample ((graphOddData o).map f) c d := by
  let op := GraphAxis.physical_graph_chart o 0 b.A⁻¹
  have hd := GraphAxis.physical_graph_donor o
  have hg := ActualRulingRatio.cgDen_ne b op.graph
  have hl : (graphReference b p l m).map jetFst=GraphRankCross.reference o l := by
    rw [OddDerivative.graph_reference_value b op.graph.physical p l m
      hd hg op.r op.refL op.gramL,GraphRankPhysical.actual_reference]
  have hm : (graphReference b p m l).map jetFst=GraphRankCross.reference o m := by
    rw [OddDerivative.graph_reference_value b op.graph.physical p m l
      hd hg op.r op.refR op.gramR,GraphRankPhysical.actual_reference]
  simp only [graphSample,← GraphBoundaryIdentities.ref_map_map,hl,hm]
  rfl

end Target

theorem actual_quotient_rows :
    (pointMatrix (graphSample (graphConstants b p l m) b p l m
      (graphCoord b p l m 0) (graphCoord b p l m 1))).mulVec
      (fun j => graphConstants b p l m (graphPacked b p l m j))=0 :=
  actual_point_rows o (graphConstants b p l m)
    (graphCoord b p l m 0) (graphCoord b p l m 1) (graph_cubic_zero b p l m)

theorem actual_cubic_value :
    MvPolynomial.map (dualJetAt (K:=L o)).value (graphCubicPoly b p l m)=
      ActualCrossQuotient.cubicPoly (L o) (ActualCubic.chartCoeff b l m) := by
  rw [← OddDerivative.cubic_jet_value b p l m]
  simp [graphCubicPoly,ActualCrossQuotient.cubicPoly,CubicReduction.eval,
    CubicReduction.mapCoeff,dualJetAt,CrossBoundary.jetFst]

theorem actual_row_value (i : Fin 328) (hi : i.val<104) (j : Fin 448) :
    MvPolynomial.map (dualJetAt (K:=L o)).value
      (graphPolyRow b p l m ⟨i.val,hi⟩ j)=
      GraphRankOddOperator.polyRow (graphOddData o) i j := by
  have hf : (MvPolynomial.map (σ:=Fin 2) (dualJetAt (K:=L o)).value).comp
      MvPolynomial.C=(MvPolynomial.C : L o →+* MvPolynomial (Fin 2) (L o)).comp
        jetFst := by
    ext a
    simp [dualJetAt,CrossBoundary.jetFst]
  rw [graphPolyRow,OddJetCoefficient.map_pointRow,graph_sample_map,hf]
  simp only [MvPolynomial.map_X]
  rw [actual_sample_value,GraphRankOddOperator.polyRow,GraphRankOddOperator.row,
    if_pos hi]
  congr 1
  apply Fin.ext
  simp [Fin.val_ofNat,Nat.mod_eq_of_lt hi]

/-- All 104 archived derivative rows follow from divisibility in the
moving cubic ring. The cubic pivot is the original exact common pivot. -/
theorem derivative_rows
    (hconstant : ∀ j,(graphPacked b p l m j).fst=0)
    (i : Fin 328) (hi : i.val<104) :
    GraphRankOddOperator.polyEquation (graphOddData o) i ∣
      ∑ j : Fin 448,GraphRankElimination.oddDerivative o j •
        GraphRankOddOperator.polyRow (graphOddData o) i j := by
  let op := GraphAxis.physical_graph_chart o 0 b.A⁻¹
  have hd := graph_derivative_divisibility_of_pivot b p l m
    (actual_quotient_rows o) (OddDerivative.graph_cubic_jet_pivot o)
    hconstant ⟨i.val,hi⟩
  rw [actual_cubic_value] at hd
  simp_rw [actual_row_value o i hi] at hd
  rw [GraphConstant.odd_interior_equation_binding o op i hi]
  simpa only [GraphRankElimination.oddDerivative,MvPolynomial.smul_eq_C_mul] using hd

end
end Brent.Paper2.Nonlinear.Receiving.ActualOddGraphInterior
