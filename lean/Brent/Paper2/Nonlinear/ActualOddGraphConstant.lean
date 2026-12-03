import Brent.Paper2.Nonlinear.ActualMovingOddBoundary
import Brent.Paper2.Nonlinear.MovingCubicRulingRows

/-! The complete constant odd remainder vanishes on the actual graph.
The interior rows use the already closed cross families, the finite
boundary uses the physical donor ratio, and the cubic ruling rows are
transported from their characteristic-zero source identity. -/
namespace Brent.Paper2.Nonlinear.Receiving.ActualGraphOddClosure
open scoped BigOperators
open PhysicalSource FirstJetPath ActualCrossReduction
open OddInterior OddJetCoefficients CrossBoundary
open RankGraph GraphRankLocal (L)
open GraphRankPhysical (physicalBase)
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _
local notation "b" => physicalBase o
local notation "p" => GraphRankJet.p o
local notation "l" => graphRoot o
local notation "m" => graphOther o

/-- All 448 constant coefficients vanish by the graph rank certificate,
after its five distinct families of physical rows have been supplied. -/
theorem actual_constant_vector_zero : GraphConstant.oddConstant o=0 := by
  let op := GraphAxis.physical_graph_chart o 0 b.A⁻¹
  obtain ⟨hx,hy⟩ := GraphConstant.graph_pencils_nonzero o op
  have hR := GraphAxis.physical_graph_receiver o
  have hO := GraphAxis.physical_graph_omega o
  have hc (h : Fin 2) := ActualGenericCrossRows.zero_of_packed op h
    (GraphCertificate.actual_graph_vector_zero o h)
  have hl : ∀ h : Fin 2,leftMatrix b (diagonalInput b) l m h=0 := by
    intro h
    funext k
    simpa only [ActualGenericCrossRows.coefficients,if_pos rfl,Pi.zero_apply]
      using hc h 0 k
  have hm : ∀ h : Fin 2,rightMatrix b (diagonalInput b) l m h=0 := by
    intro h
    funext k
    simpa [ActualGenericCrossRows.coefficients] using hc h 1 k
  apply GraphConstant.oddConstant_zero o op hx hy hR hO
    (GraphConstant.oddConstant_interior o op hR hO hl hm)
    (GraphConstant.oddConstant_boundary o op hR hO
      (ActualMovingOddBoundary.actual_boundary_closure o))
  intro i hi hj
  have hbind (j : Fin 448) :
      jetFst (graphPacked b p l m j)=GraphConstant.oddConstant o j :=
    congrFun (GraphConstant.odd_jet_constant_binding o op) j
  simp_rw [← hbind]
  exact MovingCubicRulingRows.actual_constant_rows o i hi hj

/-- The actual jet constant term is zero before any differentiated
row is used. This order removes the operator-derivative contribution
without assuming that it vanishes. -/
theorem actual_constant_zero :
    ∀ j : Fin 448,(graphPacked b p l m j).fst=0 := by
  let op := GraphAxis.physical_graph_chart o 0 b.A⁻¹
  intro j
  have h := congrFun (GraphConstant.odd_jet_constant_binding o op) j
  rw [actual_constant_vector_zero o] at h
  exact h

end
end Brent.Paper2.Nonlinear.Receiving.ActualGraphOddClosure
