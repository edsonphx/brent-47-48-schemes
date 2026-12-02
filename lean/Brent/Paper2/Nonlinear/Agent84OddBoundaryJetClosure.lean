import Brent.Paper2.Nonlinear.Agent84OddBoundaryJetCommutation
import Brent.Paper2.Nonlinear.Agent41OddDerivativeReference
import Brent.Paper2.Nonlinear.Agent51GraphBoundaryJetUnits

/-! Actual moving finite-boundary odd closure, reduced to scalar donor proportionality from a single moving cross channel. All donor commutation,
unit certificates, chart coordinates and constant reference bindings
are supplied by the physical source. -/
namespace Brent.Paper2.Nonlinear.Agent84OddBoundaryJet
open Agent27RankGraph Agent31GraphRankLocal Agent51GraphBoundary
open Agent31GraphRankPhysical (physicalBase)
open Agent62BoundaryJet
open Agent31GraphRankElimination
open Receiving PhysicalSource
open Receiving.Agent26CrossBoundary (jetFst)
open Receiving.Agent28OddJetCoefficients
open Receiving.Agent32OddInterior
open CrossPolynomialOperator (other)
open CrossProjectorBinding (Even8)
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _
set_option maxHeartbeats 0
local notation "b" => physicalBase o
local notation "p" => Agent31GraphRankJet.p o
local notation "l" => graphRoot o
local notation "m" => graphOther o
local notation "c" => actualFirst o
local notation "d" => actualSecond o

def actualCoord (ch : Fin 2) : BJ o := if ch=0 then c else d

theorem coord_value (ch : Fin 2) : (actualCoord o ch).fst=graphCoord o ch := by
  fin_cases ch <;> simp [actualCoord,graphCoord,(actual_boundary_equations o).1,
    (actual_boundary_equations o).2.1]

theorem reference_value (ch : Fin 2) :
    (referenceJet o ch).map jetFst=graphRef o ch := by
  let op := Receiving.Agent57GraphAxis.physical_graph_chart o 0 0
  have hd := Receiving.Agent57GraphAxis.physical_graph_donor o
  have hc := ActualRulingRatio.cgDen_ne b op.graph
  have hL := Receiving.Agent41OddDerivative.graph_reference_value b op.graph.physical
    p l m hd hc op.r op.refL op.gramL
  have hR := Receiving.Agent41OddDerivative.graph_reference_value b op.graph.physical
    p m l hd hc op.r op.refR op.gramR
  fin_cases ch
  · change (graphReference b p l m).map jetFst=Agent31GraphRankCross.reference o l
    rw [hL,Agent31GraphRankPhysical.actual_reference]
  · change (graphReference b p m l).map jetFst=Agent31GraphRankCross.reference o m
    rw [hR,Agent31GraphRankPhysical.actual_reference]

def actualH (ch : Fin 2) : BM o := movedH o ch (actualCoord o ch)
def actualJ (ch : Fin 2) : BM o := movedJ o ch (actualCoord o ch)

theorem H_value (ch : Fin 2) : (actualH o ch).map dualFst=graphH o ch :=
  movedH_value o ch _ (coord_value o ch) (reference_value o ch)

theorem J_value (ch : Fin 2) : (actualJ o ch).map dualFst=graphJ o ch :=
  movedJ_value o ch _ (coord_value o ch) (reference_value o ch)

theorem actualJ_binding (ch : Fin 2) :
    jetAffine (liftCoeffs o) (inverseAffineJet b p l m ch) c d=actualJ o ch := by
  fin_cases ch
  · exact graph_J_left (liftCoeffs o) b p l m c d
  · exact graph_J_right (liftCoeffs o) b p l m c d

/-- A single cross channel forces a common scalar ratio of the two physical
donor numerators over the entire moving boundary algebra. -/
theorem moving_numerators_proportional
    (ch : Fin 2)
    (hcross : ∀ h,CommutatorIdentities.cross
      (actualH o (other ch)) (actualJ o ch) (movingN o h)=0) :
    ∃ a : BJ o,movingN o 0=a • movingN o 1 := by
  exact graph_finite_proportional_jet o ch (normD o 0) (normD o 3)
    (actualH o (other ch)) (actualJ o ch)
    (movingN o 0) (movingN o 1) (donorFactor o 0) (donorFactor o 1) (Dref o)
    (normD0_value o) (normD3_value o) (H_value o (other ch)) (J_value o ch)
    (donorFactor1_value o) (frozen_value o _)
    (numerator_donor o 0) (numerator_donor o 1)
    (movingN_odd o 0) (movingN_odd o 1) (normD0_even o)
    (donorFactor_commutes o 0 0) (donorFactor_commutes o 0 1)
    (donorFactor_commutes o 3 0) (donorFactor_commutes o 3 1)
    (hcross 0) (hcross 1)

/-- The donor ratio is independent of the middle reference, so the
two cross equations at just one channel imply both odd identities. -/
theorem moving_odd_of_one_cross_channel
    (ch0 : Fin 2)
    (hcross : ∀ h,CommutatorIdentities.cross
      (actualH o (other ch0)) (actualJ o ch0) (movingN o h)=0)
    (ch : Fin 2) :
    oddAt o c d ch=0 := by
  obtain ⟨a,ha⟩ := moving_numerators_proportional o ch0 hcross
  change CommutatorIdentities.odd (movingN o 0) (movingN o 1)
    (jetAffine (liftCoeffs o) (inverseAffineJet b p l m ch) c d)=0
  unfold CommutatorIdentities.odd
  simp only [ha,Matrix.smul_mul,Matrix.mul_smul,sub_self]

theorem moving_odd_of_cross_ratio_even
    (hcross : ∀ ch h,CommutatorIdentities.cross
      (actualH o (other ch)) (actualJ o ch) (movingN o h)=0)
    (ch : Fin 2) :
    oddAt o c d ch=0 :=
  moving_odd_of_one_cross_channel o 0 (hcross 0) ch

/-- All 64 physical rows from one cross channel, cubic support,
baseline compatibility and independent constant coefficient vanishing. -/
theorem boundary_rows_of_one_cross_channel
    (ch0 : Fin 2)
    (hcross : ∀ h,CommutatorIdentities.cross
      (actualH o (other ch0)) (actualJ o ch0) (movingN o h)=0)
    (hl : (sourceCubic o).ccc=0) (hm : (sourceCubic o).ddd=0)
    (hb : baselineCommutes o)
    (hconstant : ∀ j,(packed o j).fst=0) :
    ∀ i : Fin 64,AdjoinRoot.mk (boundaryQuadratic o)
      (boundaryNumerator o (oddDerivative o) i)=0 := by
  obtain ⟨h0,h1,h3⟩ := normalized_values o
  exact actual_boundary_rows_of_odd o (a_value o) (e_value o) (leading_nonzero o)
    h0 h1 h3 hl hm hb hconstant (moving_odd_of_one_cross_channel o ch0 hcross)

theorem boundary_rows_of_moving_cross_ratio_even
    (hcross : ∀ ch h,CommutatorIdentities.cross
      (actualH o (other ch)) (actualJ o ch) (movingN o h)=0)
    (hl : (sourceCubic o).ccc=0) (hm : (sourceCubic o).ddd=0)
    (hb : baselineCommutes o)
    (hconstant : ∀ j,(packed o j).fst=0) :
    ∀ i : Fin 64,AdjoinRoot.mk (boundaryQuadratic o)
      (boundaryNumerator o (oddDerivative o) i)=0 :=
  boundary_rows_of_one_cross_channel o 0 (hcross 0) hl hm hb hconstant

/-- Compatibility interface for consumers supplying moving-reference parity. -/
theorem moving_odd_of_cross
    (hH : ∀ ch,Even8 (actualH o ch))
    (hJ : ∀ ch,Even8 (actualJ o ch))
    (hcross : ∀ ch h,CommutatorIdentities.cross
      (actualH o (other ch)) (actualJ o ch) (movingN o h)=0)
    (ch : Fin 2) :
    oddAt o c d ch=0 := by
  exact moving_odd_of_cross_ratio_even o hcross ch

/-- Compatibility interface for the original 64-row theorem. -/
theorem boundary_rows_of_moving_cross
    (hH : ∀ ch,Even8 (actualH o ch))
    (hJ : ∀ ch,Even8 (actualJ o ch))
    (hcross : ∀ ch h,CommutatorIdentities.cross
      (actualH o (other ch)) (actualJ o ch) (movingN o h)=0)
    (hl : (sourceCubic o).ccc=0) (hm : (sourceCubic o).ddd=0)
    (hb : baselineCommutes o)
    (hconstant : ∀ j,(packed o j).fst=0) :
    ∀ i : Fin 64,AdjoinRoot.mk (boundaryQuadratic o)
      (boundaryNumerator o (oddDerivative o) i)=0 := by
  exact boundary_rows_of_moving_cross_ratio_even o hcross hl hm hb hconstant

end
end Brent.Paper2.Nonlinear.Agent84OddBoundaryJet
