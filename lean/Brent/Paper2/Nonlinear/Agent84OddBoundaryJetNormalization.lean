import Brent.Paper2.Nonlinear.Agent62BoundaryJetPhysicalLine
import Brent.Paper2.Nonlinear.Agent57GraphAxisOpen
import Brent.Paper2.Nonlinear.Agent51GraphBoundaryCubic
import Brent.Paper2.Nonlinear.Agent41OddDerivativePivot

/-! Bind the constant coefficients of the actual moving boundary cubic
to the certified physical graph quadratic. The tangent of the cubic
coefficient is not assumed to vanish. -/
namespace Brent.Paper2.Nonlinear.Agent84OddBoundaryJet
open Agent27RankGraph Agent31GraphRankLocal Agent51GraphBoundary
open Agent31GraphRankPhysical (physicalBase)
open Agent31GraphRankBoundary (el em d0 d1 bs bt value coeff0 coeff1 coeff2)
open Agent62BoundaryJet
open Receiving Receiving.ActualCrossReduction
open Receiving.Agent26CrossBoundary (jetFst mixLeftJet_fst mixRightJet_fst)
open Receiving.Agent43OddBoundary
open Receiving.Agent29FinalBoundary (q0 q1 q2 actualValue)
open Receiving.Agent29FinalBoundaryTransfer (line0 line1)
open Receiving.Worker17 (reciprocal)
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _
set_option maxHeartbeats 0

theorem a_value : (aJet o).fst=el o := by
  change jetFst (aJet o)=el o
  rw [aJet,mixLeftJet_fst,el_physical]

theorem e_value : (eJet o).fst=em o := by
  change jetFst (eJet o)=em o
  rw [eJet,mixRightJet_fst,em_physical]

theorem e_nonzero : (eJet o).fst≠0 := by
  rw [e_value]
  exact Agent31GraphRankBoundary.em_ne o

theorem source_value :
    CubicReduction.mapCoeff jetFst (sourceCubic o)=
      ActualCubic.chartCoeff (physicalBase o) (graphRoot o) (graphOther o) :=
  Receiving.Agent41OddDerivative.cubic_jet_value _ _ _ _

theorem line_value (i : Fin 4) :
    (lineJet o i).fst=
      lineCoeff (ActualCubic.chartCoeff (physicalBase o) (graphRoot o) (graphOther o))
        (d0 o) (d1 o) i := by
  obtain ⟨hu,hw⟩ := line_values o (a_value o) (e_value o)
  change jetFst (lineCoeff (sourceCubic o) (lineU o) (lineW o) i)=_
  rw [lineCoeff_map,source_value]
  change lineCoeff _ (lineU o).fst (lineW o).fst i=_
  rw [hu,hw]

/-- All four constant coefficients of the line restriction are
identified in characteristic zero. The factor 2 comes from the
archived exact interpolation at 0, 1 and -1. -/
theorem line_coefficients :
    coeff0 (value o)=2*(lineJet o 0).fst ∧
    coeff1 (value o)=2*(lineJet o 1).fst ∧
    coeff2 (value o)=2*(lineJet o 2).fst ∧
    (lineJet o 3).fst=0 := by
  let op := Receiving.Agent57GraphAxis.physical_graph_chart o 0 0
  let q := ActualCubic.chartCoeff (physicalBase o) (graphRoot o) (graphOther o)
  obtain ⟨hc,hd,hm⟩ := cubic_coeffs op
  obtain ⟨h0,h1,h2⟩ := actual_line_coefficients op
  dsimp only at h0 h1 h2
  rw [← em_physical o] at h0
  rw [← el_physical o,← em_physical o] at h1 h2
  change q0 (actualValue (physicalBase o) (graphRoot o) (graphOther o))=
    2*lineC0 q (d0 o) at h0
  change q1 (actualValue (physicalBase o) (graphRoot o) (graphOther o))=
    2*lineC1 q (d0 o) (d1 o) at h1
  change q2 (actualValue (physicalBase o) (graphRoot o) (graphOther o))=
    2*lineC2 q (d0 o) (d1 o) at h2
  rw [← value_physical o] at h0 h1 h2
  have hmix : q.ccd*em o=q.cdd*el o := by
    rw [el_physical,em_physical]
    exact hm
  have h3 := line_cubic_coefficient q (el o) (em o)
    (Agent31GraphRankBoundary.em_ne o) hmix
  change q.ccd*d1 o+q.cdd*(d1 o)^2=0 at h3
  have hc' : q.ccc=0 := hc
  have hd' : q.ddd=0 := hd
  refine ⟨?_,?_,?_,?_⟩
  · rw [line_value]
    simpa [lineCoeff,lineC0,hc',hd'] using h0
  · rw [line_value]
    simpa [lineCoeff,lineC1,hc',hd'] using h1
  · rw [line_value]
    simpa [lineCoeff,lineC2,hc',hd'] using h2
  · rw [line_value]
    simpa [lineCoeff,hc',hd'] using h3

theorem leading_nonzero : (lineJet o 2).fst≠0 := by
  intro h
  have hz := (line_coefficients o).2.2.1
  rw [h,mul_zero] at hz
  exact physical_quadratic_leading_ne o (by
    rw [← value_physical o]
    exact hz)

theorem norm_value (i : Fin 4) :
    (normJet o i).fst=(lineJet o i).fst/(lineJet o 2).fst := by
  simp [normJet,leadInv,reciprocal,TrivSqZeroExt.fst_mul,div_eq_mul_inv,mul_comm]

theorem normalized_values :
    (normJet o 0).fst=bt o ∧
    (normJet o 1).fst=bs o ∧
    (normJet o 3).fst=0 := by
  obtain ⟨h0,h1,h2,h3⟩ := line_coefficients o
  refine ⟨?_,?_,?_⟩
  · rw [norm_value,bt,h0,h2]
    field_simp [leading_nonzero o] <;> ring
  · rw [norm_value,bs,h1,h2]
    field_simp [leading_nonzero o] <;> ring
  · rw [norm_value,h3,zero_div]

/-- Actual moving root on the physical scalar line and determinant
cubic, with all five constant-normalization obligations discharged. -/
theorem actual_boundary_equations :
    (actualFirst o).fst=graphZ o ∧
    (actualSecond o).fst=graphSecond o ∧
    1+liftCoeffs o (aJet o)*actualFirst o+
      liftCoeffs o (eJet o)*actualSecond o=0 ∧
    CubicReduction.eval (CubicReduction.mapCoeff (liftCoeffs o) (sourceCubic o))
      (actualFirst o) (actualSecond o)=0 := by
  obtain ⟨h0,h1,h3⟩ := normalized_values o
  exact ⟨actualFirst_value o,actualSecond_value o (a_value o) (e_value o),
    actual_scalar_zero o (e_nonzero o),
    actual_moving_cubic_zero o (leading_nonzero o) h0 h1 h3⟩

end
end Brent.Paper2.Nonlinear.Agent84OddBoundaryJet
