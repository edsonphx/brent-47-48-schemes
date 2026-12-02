import Brent.Paper2.Nonlinear.Agent62BoundaryJetPhysicalLine
import Brent.Paper2.Nonlinear.Agent41OddDerivativePivot
import Brent.Paper2.Nonlinear.Agent32OddInteriorGraphBinding

/-! The finite-boundary row interface is the actual moving physical
odd commutator, evaluated with the seven archived coefficients.
No vanishing of the graph constant vector is inferred here. -/
namespace Brent.Paper2.Nonlinear.Agent62BoundaryJet
open scoped BigOperators
open Agent27RankGraph Agent31GraphRankLocal Agent51GraphBoundary
open Agent31GraphRankElimination
open Agent31GraphRankPhysical (physicalBase)
open Agent31GraphRankBoundary (el em bs bt)
open Receiving.Agent28OddJetCoefficients
open Receiving.Agent32OddInterior
open Agent44OddClosure (evalIndex evalIndex_decode selectedMon eval_contraction)
open CrossPolynomialOperator (block)
open CrossProjectorBinding (vec)
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _

local notation "bₒ" => physicalBase o
local notation "pₒ" => Agent31GraphRankJet.p o
local notation "lₒ" => graphRoot o
local notation "mₒ" => graphOther o

def baselineCommutes : Prop :=
  ∀ ch : Fin 2,
    physicalOddAffine bₒ pₒ lₒ mₒ 0 0*inverseAffineJet bₒ pₒ lₒ mₒ ch 0*
      physicalOddAffine bₒ pₒ lₒ mₒ 1 0=
    physicalOddAffine bₒ pₒ lₒ mₒ 1 0*inverseAffineJet bₒ pₒ lₒ mₒ ch 0*
      physicalOddAffine bₒ pₒ lₒ mₒ 0 0

def oddAt (c d : BJ o) (ch : Fin 2) : Matrix (Fin 8) (Fin 8) (BJ o) :=
  CommutatorIdentities.odd
    (jetAffine (liftCoeffs o) (physicalOddAffine bₒ pₒ lₒ mₒ 0) c d)
    (jetAffine (liftCoeffs o) (physicalOddAffine bₒ pₒ lₒ mₒ 1) c d)
    (jetAffine (liftCoeffs o) (inverseAffineJet bₒ pₒ lₒ mₒ ch) c d)

theorem movingRow_eval (c d : BJ o) (g ch : Fin 2) (e : Fin 16) :
    movingRow o c d (evalIndex g ch e)=
      vec (block (evalSeven (graphSample (liftCoeffs o) bₒ pₒ lₒ mₒ c d)
        (graphMapped (liftCoeffs o) bₒ pₒ lₒ mₒ) ch) g) e := by
  rw [← eval_pack]
  unfold movingRow
  rw [eval_contraction,graphMapped_pack]
  change (∑ k : Fin 7,liftCoeffs o (packed o (column g ch k e))*
      selectedMon c d ch k false)=
    ∑ k : Fin 7,OddJetCoefficient.mon c d ch.val k*
      liftCoeffs o (packed o (column g ch k e))
  apply Finset.sum_congr rfl
  intro k _
  simp [selectedMon,mul_comm]

theorem movingRow_physical (c d : BJ o)
    (hl : (sourceCubic o).ccc=0) (hm : (sourceCubic o).ddd=0)
    (hb : baselineCommutes o)
    (hz : CubicReduction.eval (CubicReduction.mapCoeff (liftCoeffs o)
      (sourceCubic o)) c d=0)
    (g ch : Fin 2) (e : Fin 16) :
    movingRow o c d (evalIndex g ch e)=vec (block (oddAt o c d ch) g) e := by
  rw [movingRow_eval]
  exact congrArg (fun x => vec (block x g) e)
    (graph_eval_reduced (liftCoeffs o) bₒ pₒ lₒ mₒ
      (Receiving.Agent41OddDerivative.graph_cubic_jet_pivot o)
      hl hm hb c d hz ch)

theorem actual_boundary_rows_of_odd
    (ha : (aJet o).fst=el o) (he : (eJet o).fst=em o)
    (h2 : (lineJet o 2).fst≠0)
    (hn0 : (normJet o 0).fst=bt o)
    (hn1 : (normJet o 1).fst=bs o)
    (hn3 : (normJet o 3).fst=0)
    (hl : (sourceCubic o).ccc=0) (hm : (sourceCubic o).ddd=0)
    (hb : baselineCommutes o)
    (hconstant : ∀ j,(packed o j).fst=0)
    (hodd : ∀ ch,oddAt o (actualFirst o) (actualSecond o) ch=0) :
    ∀ i : Fin 64,AdjoinRoot.mk (boundaryQuadratic o)
      (boundaryNumerator o (oddDerivative o) i)=0 := by
  apply finite_boundary_derivative_rows o (actualFirst o) (actualSecond o)
    (actualFirst_value o) (actualSecond_value o ha he) hconstant
  intro i
  rw [← evalIndex_decode i,
    movingRow_physical o _ _ hl hm hb (actual_moving_cubic_zero o h2 hn0 hn1 hn3),
    hodd]
  rfl

end
end Brent.Paper2.Nonlinear.Agent62BoundaryJet
