import Brent.Paper2.Nonlinear.Agent104DerivativeClosureRank
import Brent.Paper2.Nonlinear.Agent98MovingTraceQuotient
import Brent.Paper2.Nonlinear.Agent34PhysicalUnitsGraphPivot
import Brent.Paper2.Nonlinear.Agent38ComplementBindingElimination

/-! Agent 95: explicit weighted witness replay and removal of redundant
physical hypotheses from the graph derivative rank chain.
The residue checks certify rank only, never generic vanishing. -/
namespace Brent.Paper2.Nonlinear.Agent131WeightedRank
open scoped BigOperators
open CrossPolynomialOperator
open CrossRuling (F)
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩

def sampleWeight (o : Fin 2) (i : Fin 20) : F :=
  WeightedCrossProjector.commonWeight
    (q (witness o).left (CrossRuling.points o i).1)
    (q (witness o).right (CrossRuling.points o i).2)

def weightReceipt (o : Fin 2) : Fin 20 → F :=
  if o = 0 then
    ![825,253,108,719,364,168,1,719,479,1020,709,1005,71,416,234,834,278,16,530,643]
  else
    ![115,460,432,302,852,416,979,917,877,561,876,1005,766,104,64,349,292,643,4,605]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem sample_weight_receipt : ∀ o i, sampleWeight o i = weightReceipt o i := by
  decide

/-- The boundary templates use sample zero, not a fabricated
extra weight. All 1008 rows, including the 48 boundary rows,
are covered by the exact same nonzero-weight witness. -/
def rowWeight (o : Fin 2) (i : Fin 1008) : F :=
  sampleWeight o (sampleIndex i)

theorem row_weight_ne (o : Fin 2) (i : Fin 1008) : rowWeight o i ≠ 0 :=
  WeightedCrossRank.sample_weight_ne o (sampleIndex i)

def weightedMinor (o g : Fin 2) : Matrix (Fin 160) (Fin 160) F :=
  fun i j => rowWeight o (CrossRuling.selected i) * CrossRuling.minor o g i j

/-- Explicit row scaling of the selected rank certificate.
No additional numerical rank assumption is introduced. -/
theorem weighted_minor_factor (o g : Fin 2) :
    weightedMinor o g =
      Matrix.diagonal (fun i => rowWeight o (CrossRuling.selected i)) *
        CrossRuling.minor o g := by
  ext i j
  simp [weightedMinor, Matrix.diagonal_mul]

theorem weighted_minor_nonzero (o g : Fin 2) :
    (weightedMinor o g).det ≠ 0 := by
  rw [weighted_minor_factor, Matrix.det_mul, Matrix.det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr
    (fun i _ => row_weight_ne o (CrossRuling.selected i)))
    (CrossRuling.minor_nonzero o g)

end Brent.Paper2.Nonlinear.Agent131WeightedRank

namespace Brent.Paper2.Nonlinear.Receiving.Agent131WeightedRank
open PhysicalSource FirstJetPath ActualCrossReduction
open Agent35CrossComplement
open Agent27RankGraph (graphRoot graphOther)
open Agent31GraphRankLocal (L context regular_ne)
open Agent31GraphRankPhysical (physicalBase)
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _

/-- Actual graph receiver unit, transferred from the physical source
rather than assumed as a new input to the derivative theorem. -/
theorem graph_receiver_nonzero :
    (R (physicalBase o).physical 1).det ≠ 0 := by
  rw [← Agent31GraphRankPhysical.sourceR_binding o 1]
  exact regular_ne o
    (ModularRegularAt.matrix_det (context o)
      (Agent31GraphRankCross.sourceR_regular o 1)) (by decide)

/-- Actual graph pairing unit, using the certified local-ring lift. -/
theorem graph_omega_nonzero :
    (Om (physicalBase o).physical).det ≠ 0 := by
  rw [← Agent31GraphRankPhysical.sourceOm_binding o]
  exact Agent34PhysicalUnitsGraphPivot.graph_omega_ne o

/-- The two common-quadratic graph root zeros needed for the ruling
rows are consequences of the already-required constant-vector zero.
They are not independent physical assumptions. -/
theorem common_roots_of_constant_vector
    (op : OpenChart (physicalBase o) (diagonalInput (physicalBase o))
      (graphRoot o) (graphOther o))
    (hConst : ∀ g : Fin 2, ActualGenericCrossRows.actualVector (physicalBase o)
      (diagonalInput (physicalBase o)) (graphRoot o) (graphOther o) 0 g = 0)
    (g : Fin 2) :
    (actualCommonPoly (physicalBase o) 0 g (CrossPolynomialOperator.other g)).map
      (Polynomial.evalRingHom (graphRoot o)) = 0 ∧
    (actualCommonPoly (physicalBase o) 0 g (CrossPolynomialOperator.other g)).map
      (Polynomial.evalRingHom (graphOther o)) = 0 := by
  have hM := ActualGenericCrossRows.zero_of_packed op 0 hConst
  have hL : leftMatrix (physicalBase o) (diagonalInput (physicalBase o))
      (graphRoot o) (graphOther o) 0 0 = 0 := by
    simpa only [ActualGenericCrossRows.coefficients, if_pos rfl] using hM 0 0
  have hR : rightMatrix (physicalBase o) (diagonalInput (physicalBase o))
      (graphRoot o) (graphOther o) 0 1 = 0 := by
    simpa only [ActualGenericCrossRows.coefficients,
      if_neg (show (1 : Fin 2) ≠ 0 by decide)] using hM 1 1
  have h := actualCommonPoly_zero_iff_blocks op 0 g
    (CrossPolynomialOperator.other g) (graph_receiver_nonzero o)
    (graph_omega_nonzero o) (Agent52PhysicalUnits.graph_eta_den_nonzero o)
    (Agent52GraphPivot.graph_ccd_nonzero o)
  constructor
  · apply h.1.mpr
    rw [hL]
    rfl
  · apply h.2.mpr
    rw [hR]
    rfl

end
end Brent.Paper2.Nonlinear.Receiving.Agent131WeightedRank
