import Brent.Paper2.Nonlinear.Agent58GraphConstantOdd

/-! Exact physical premises for the remaining constant odd kernel.
Neither a derivative identity nor odd constant vanishing is assumed. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent58GraphConstant
open scoped BigOperators
open PhysicalSource ActualCubic ActualCrossReduction ActualNumerators ActualCrossQuotient
open FirstJetPath (diagonalInput)
open Agent29FinalRemainder (packed coefficient reduced)
open Agent44OddClosure (evalIndex evalIndex_decode selectedMon eval_contraction)
open Agent28OddJetCoefficients (physIndex)
open Agent27RankGraph Agent31GraphRankLocal
open Agent31GraphRankPhysical (physicalBase)
open Agent31GraphRankOdd (graphOddData)
open Agent31GraphRankOddOperator (polyRow polyEquation row)
open Agent51GraphBoundary (ofGraph graphZ graphSecond)
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem odd_interior_row_binding (i : Fin 328) (hi : i.val<104) (j : Fin 448) :
    polyRow (graphOddData o) i j=
      Agent32OddInterior.polyInterior (CrossPolynomialOperator.physicalData
        (physicalBase o) (graphRoot o) (graphOther o)) ⟨i.val,hi⟩ j := by
  have hidx : Fin.ofNat 104 i.val=(⟨i.val,hi⟩ : Fin 104) := by
    apply Fin.ext
    simp [Fin.val_ofNat,Nat.mod_eq_of_lt hi]
  unfold polyRow row Agent32OddInterior.polyInterior
  rw [if_pos hi,hidx]
  simp only [Agent31GraphRankOddOperator.sample,graphOddData,
    Agent31GraphRankOddOperator.Data.map,Agent30OddRankPolynomial.Data.map,
    Agent32OddInterior.genericSample,Agent32OddInterior.interiorSample,
    Agent30OddRankPolynomial.comm,Agent32OddInterior.comm16,
    CrossPolynomialOperator.Data.map,← Agent31GraphRankPhysical.actual_cross_data]

theorem odd_interior_equation_binding
    (op : OpenChart (physicalBase o) (diagonalInput (physicalBase o))
      (graphRoot o) (graphOther o))
    (i : Fin 328) (hi : i.val<104) :
    polyEquation (graphOddData o) i=
      cubicPoly (L o) (chartCoeff (physicalBase o) (graphRoot o) (graphOther o)) := by
  rw [← ActualGenericCrossRows.polyCubic_binding op,
    ← Agent31GraphRankPhysical.actual_cross_data]
  unfold polyEquation Agent31GraphRankOddOperator.equation
  rw [if_pos hi]
  rfl

theorem oddConstant_interior
    (op : OpenChart (physicalBase o) (diagonalInput (physicalBase o))
      (graphRoot o) (graphOther o))
    (hR : (R (physicalBase o).physical 1).det≠0)
    (hO : (Om (physicalBase o).physical).det≠0)
    (hL : ∀ h : Fin 2,leftMatrix (physicalBase o) (diagonalInput (physicalBase o))
      (graphRoot o) (graphOther o) h=0)
    (hM : ∀ h : Fin 2,rightMatrix (physicalBase o) (diagonalInput (physicalBase o))
      (graphRoot o) (graphOther o) h=0)
    (i : Fin 328) (hi : i.val<104) :
    polyEquation (graphOddData o) i ∣
      ∑ j : Fin 448,oddConstant o j • polyRow (graphOddData o) i j := by
  simp only [odd_interior_equation_binding o op i hi,
    odd_interior_row_binding o i hi,oddConstant,
    Agent44OddClosure.Packing.vectors_same]
  exact Agent32OddInterior.interior_divisibility op
    (Agent52GraphPivot.graph_ccd_nonzero o) hR hO hL hM ⟨i.val,hi⟩

theorem odd_boundary_eval_binding (i : Fin 64) (j : Fin 448) :
    AdjoinRoot.mk (Agent31GraphRankElimination.boundaryQuadratic o)
      (Agent31GraphRankElimination.boundaryRow o i j)=
        OddJetCoefficient.evalRow (graphZ o) (graphSecond o) i j false := by
  rw [Agent31GraphRankElimination.boundaryRow,OddJetCoefficient.map_evalRow]
  simp [graphZ,graphSecond,ofGraph,AdjoinRoot.mk_C,AdjoinRoot.mk_X]

theorem odd_boundary_row_binding (g ch : Fin 2) (e : Fin 16) :
    AdjoinRoot.mk (Agent31GraphRankElimination.boundaryQuadratic o)
      (Agent31GraphRankElimination.boundaryNumerator o (oddConstant o)
        (evalIndex g ch e))=
      Agent29FinalRemainder.liftSeven (ofGraph o) (physicalBase o)
        (diagonalInput (physicalBase o)) (graphRoot o) (graphOther o) ch
        (graphZ o) (graphSecond o)
        (physIndex g (Fin.ofNat 4 (e.val/4)))
        (physIndex g (Fin.ofNat 4 e.val)) := by
  simp only [Agent31GraphRankElimination.boundaryNumerator,map_sum,map_mul,
    AdjoinRoot.mk_C,odd_boundary_eval_binding]
  change (∑ j : Fin 448,ofGraph o (oddConstant o j)*
    OddJetCoefficient.evalRow (graphZ o) (graphSecond o) (evalIndex g ch e) j false)=_
  rw [eval_contraction]
  simp [selectedMon,oddConstant,odd_packed_entry,Agent29FinalRemainder.liftSeven,
    Matrix.sum_apply,Matrix.smul_apply,Matrix.map_apply,smul_eq_mul,mul_comm]

/-- The finite boundary premise is the two physical odd commutators
over the graph boundary algebra, not 64 unbound row assumptions. -/
def GraphBoundaryClosure : Prop :=
  ∀ ch : Fin 2,
    CommutatorIdentities.odd
      (liftAffine (ofGraph o) (oddAffine (EtaArchive.actualSource (physicalBase o))
        (diagonalInput (physicalBase o)) (graphRoot o) (graphOther o) 0)
        (graphZ o) (graphSecond o))
      (liftAffine (ofGraph o) (oddAffine (EtaArchive.actualSource (physicalBase o))
        (diagonalInput (physicalBase o)) (graphRoot o) (graphOther o) 1)
        (graphZ o) (graphSecond o))
      (liftAffine (ofGraph o) (Agent29FinalRemainder.inverseSlots (physicalBase o)
        (graphRoot o) (graphOther o) ch) (graphZ o) (graphSecond o))=0

theorem oddConstant_boundary
    (op : OpenChart (physicalBase o) (diagonalInput (physicalBase o))
      (graphRoot o) (graphOther o))
    (hR : (R (physicalBase o).physical 1).det≠0)
    (hO : (Om (physicalBase o).physical).det≠0)
    (hb : GraphBoundaryClosure o) (i : Fin 64) :
    AdjoinRoot.mk (Agent31GraphRankElimination.boundaryQuadratic o)
      (Agent31GraphRankElimination.boundaryNumerator o (oddConstant o) i)=0 := by
  rw [← evalIndex_decode i,odd_boundary_row_binding,
    ← Agent29FinalRemainder.physical_lift (ofGraph o) op
      (Agent52GraphPivot.graph_ccd_nonzero o) hR hO _
        (graphZ o) (graphSecond o) (Agent51GraphBoundary.physical_cubic_zero o op)]
  rw [hb _]
  rfl

/-- The odd first-jet constant term is the physical graph vector;
this does not require any rank or derivative identity. -/
theorem odd_jet_constant_binding
    (op : OpenChart (physicalBase o) (diagonalInput (physicalBase o))
      (graphRoot o) (graphOther o)) :
    (fun t => Agent26CrossBoundary.jetFst (Agent32OddInterior.graphPacked
      (physicalBase o) (Agent31GraphRankJet.p o) (graphRoot o) (graphOther o) t))=
      oddConstant o :=
  Agent41OddDerivative.graph_packed_value (physicalBase o) op.graph.physical
    (Agent31GraphRankJet.p o) (graphRoot o) (graphOther o) 0 (physicalBase o).A⁻¹
    op.distinct op.Qunit (CubicBalance.donorRefUnit _ op.graph.physical op.donor)
    (ActualRulingRatio.cgDen_ne _ op.graph) op.r op.refL op.refR op.gramL op.gramR

theorem odd_jet_constant_zero
    (op : OpenChart (physicalBase o) (diagonalInput (physicalBase o))
      (graphRoot o) (graphOther o))
    (hx : (Agent39GraphZeros.pencil (physicalBase o) (graphRoot o)).det≠0)
    (hy : (Agent39GraphZeros.pencil (physicalBase o) (graphOther o)).det≠0)
    (hR : (R (physicalBase o).physical 1).det≠0)
    (hO : (Om (physicalBase o).physical).det≠0)
    (hL : ∀ h : Fin 2,leftMatrix (physicalBase o) (diagonalInput (physicalBase o))
      (graphRoot o) (graphOther o) h=0)
    (hM : ∀ h : Fin 2,rightMatrix (physicalBase o) (diagonalInput (physicalBase o))
      (graphRoot o) (graphOther o) h=0)
    (hb : GraphBoundaryClosure o)
    (h3 : ∀ i : Fin 328,232≤i.val → i.val<264 →
      ∑ j : Fin 448,oddConstant o j*row (graphOddData o) 0 0 i j=0) :
    ∀ t : Fin 448,(Agent32OddInterior.graphPacked (physicalBase o)
      (Agent31GraphRankJet.p o) (graphRoot o) (graphOther o) t).fst=0 := by
  have hz := oddConstant_zero o op hx hy hR hO
    (oddConstant_interior o op hR hO hL hM)
    (oddConstant_boundary o op hR hO hb) h3
  intro t
  have h := congrFun (odd_jet_constant_binding o op) t
  rw [hz] at h
  exact h


/-- The actual constant vector requires only the independent pure-axis
identities, finite boundary and cubic ruling. All physical chart units
are constructed before rank elimination; the full cross families are
then obtained from the separate 160-column certificate. -/
theorem oddConstant_zero_of_physical_axes
    (hL : ∀ h : Fin 2,leftMatrix (physicalBase o) (diagonalInput (physicalBase o))
      (graphRoot o) (graphOther o) h 0=0)
    (hM : ∀ h : Fin 2,rightMatrix (physicalBase o) (diagonalInput (physicalBase o))
      (graphRoot o) (graphOther o) h 1=0)
    (hb : GraphBoundaryClosure o)
    (h3 : ∀ i : Fin 328,232≤i.val → i.val<264 →
      ∑ j : Fin 448,oddConstant o j*row (graphOddData o) 0 0 i j=0) :
    oddConstant o=0 := by
  have op : OpenChart (physicalBase o) (diagonalInput (physicalBase o))
      (graphRoot o) (graphOther o) :=
    Agent57GraphAxis.physical_graph_chart o 0 (physicalBase o).A⁻¹
  obtain ⟨hx,hy⟩ := graph_pencils_nonzero o op
  have hR := Agent57GraphAxis.physical_graph_receiver o
  have hO := Agent57GraphAxis.physical_graph_omega o
  have hl : ∀ h : Fin 2,leftMatrix (physicalBase o) (diagonalInput (physicalBase o))
      (graphRoot o) (graphOther o) h=0 := by
    intro h
    funext k
    simpa only [ActualGenericCrossRows.coefficients,if_pos rfl,Pi.zero_apply] using
      cross_matrices_zero_of_physical_axes o h (hL h) (hM h) 0 k
  have hm : ∀ h : Fin 2,rightMatrix (physicalBase o) (diagonalInput (physicalBase o))
      (graphRoot o) (graphOther o) h=0 := by
    intro h
    funext k
    simpa [ActualGenericCrossRows.coefficients] using
      cross_matrices_zero_of_physical_axes o h (hL h) (hM h) 1 k
  exact oddConstant_zero o op hx hy hR hO
    (oddConstant_interior o op hR hO hl hm)
    (oddConstant_boundary o op hR hO hb) h3


end
end Brent.Paper2.Nonlinear.Receiving.Agent58GraphConstant
