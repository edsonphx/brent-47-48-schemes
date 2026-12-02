import Brent.Paper2.Nonlinear.Agent51GraphBoundaryUnits
import Brent.Paper2.Nonlinear.Agent43OddBoundaryCubic
import Brent.Paper2.Nonlinear.Agent33MarkedDescentPencils
import Brent.Paper2.Nonlinear.Agent35CrossComplementReferenceGauge

/-! The actual graph boundary quadratic is the restriction of the
physical cubic to the actual odd scalar-zero line. -/
namespace Brent.Paper2.Nonlinear.Agent51GraphBoundary
open Agent27RankGraph Agent31GraphRankLocal Agent31GraphRankPhysical
open Agent31GraphRankBoundary (ea ec el em d0 d1 bs bt value coeff0 coeff1 coeff2)
open Receiving Receiving.ActualDonorCancellation Receiving.ActualNumerators
open Receiving.Agent29FinalBoundary Receiving.Agent29FinalBoundaryTransfer
open Receiving.ActualCrossReduction
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
local instance : DecidableEq Agent27RankSource.K := Classical.decEq _
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _

theorem ea_physical : ea o=Ea (physicalBase o) := by
  unfold ea Ea
  rw [Agent33MarkedDescentPencils.boundaryRow_map,
    Agent33MarkedDescentNaturality.gauge_map]
  rfl

theorem ec_physical : ec o=Ec (physicalBase o) := by
  unfold ec Ec
  rw [Agent33MarkedDescentPencils.boundaryRow_map,
    Agent33MarkedDescentNaturality.gauge_map]
  rfl

theorem el_physical : el o=mixLeft (EtaArchive.actualSource (physicalBase o))
    (graphRoot o) (graphOther o) 0 := by
  rw [mixLeft_scalar,el,ea_physical,ec_physical]

theorem em_physical : em o=mixRight (EtaArchive.actualSource (physicalBase o))
    (graphRoot o) (graphOther o) 0 := by
  rw [Agent35CrossComplement.mixRight_scalar _ _ _ (distinct o),
    em,ea_physical,ec_physical]

theorem actual_line : 1+ofGraph o (mixLeft (EtaArchive.actualSource (physicalBase o))
    (graphRoot o) (graphOther o) 0)*graphZ o+
    ofGraph o (mixRight (EtaArchive.actualSource (physicalBase o))
      (graphRoot o) (graphOther o) 0)*graphSecond o=0 := by
  rw [← el_physical o,← em_physical o]
  exact Agent43OddBoundary.mapped_boundary_line (ofGraph o) (el o) (em o)
    (Agent31GraphRankBoundary.em_ne o) (graphZ o)

theorem value_physical :
    value o=actualValue (physicalBase o) (graphRoot o) (graphOther o) := by
  funext x
  unfold value actualValue boundaryValue
  rw [← el_physical o,← em_physical o,partner_affine,
    Agent31GraphRankPhysical.actual_cross_data]
  unfold CrossPolynomialOperator.cubic CrossPolynomialOperator.physicalData
    CrossPolynomialOperator.physicalRef CrossPolynomialOperator.H
  dsimp only
  have h :
      (PhysicalReference.refR (physicalBase o) (graphOther o)+
        (d0 o+d1 o*x) • PhysicalReference.refU (physicalBase o) (graphOther o))-
      (PhysicalReference.refR (physicalBase o) (graphRoot o)+
        x • PhysicalReference.refU (physicalBase o) (graphRoot o))=
      PhysicalReference.refR (physicalBase o) (graphOther o)-
        PhysicalReference.refR (physicalBase o) (graphRoot o)+
        x • (-PhysicalReference.refU (physicalBase o) (graphRoot o))+
        (line0 (em o)+line1 (el o) (em o)*x) •
          PhysicalReference.refU (physicalBase o) (graphOther o) := by
    change _ = _ + _ + _
    rw [show line0 (em o)=d0 o from rfl,
      show line1 (el o) (em o)=d1 o from rfl,smul_neg]
    abel
  rw [h]
  rfl

theorem physical_quadratic_leading_ne :
    q2 (actualValue (physicalBase o) (graphRoot o) (graphOther o))≠0 := by
  rw [← value_physical o]
  exact regular_ne o (Agent31GraphRankBoundary.coeff_regular o).2.2
    (Agent31GraphRankBoundary.witness_coeff2_ne o)

theorem physical_cubic_zero {v : Input (L o)}
    (hv : OpenChart (physicalBase o) v (graphRoot o) (graphOther o)) :
    CubicReduction.eval (CubicReduction.mapCoeff (ofGraph o)
      (ActualCubic.chartCoeff (physicalBase o) (graphRoot o) (graphOther o)))
      (graphZ o) (graphSecond o)=0 := by
  have hs : q1 (actualValue (physicalBase o) (graphRoot o) (graphOther o))/
      q2 (actualValue (physicalBase o) (graphRoot o) (graphOther o))=bs o := by
    rw [← value_physical o]
    rfl
  have ht : q0 (actualValue (physicalBase o) (graphRoot o) (graphOther o))/
      q2 (actualValue (physicalBase o) (graphRoot o) (graphOther o))=bt o := by
    rw [← value_physical o]
    rfl
  have hz := graph_z_relation o
  rw [← hs,← ht] at hz
  have h := Agent43OddBoundary.mapped_boundary_cubic (ofGraph o) hv
    (physical_quadratic_leading_ne o) (graphZ o) hz
  dsimp only at h
  rw [← el_physical o,← em_physical o] at h
  exact h
end
end Brent.Paper2.Nonlinear.Agent51GraphBoundary
