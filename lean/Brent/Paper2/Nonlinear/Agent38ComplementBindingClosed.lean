import Brent.Paper2.Nonlinear.Agent38ComplementBindingClearing
import Brent.Paper2.Nonlinear.Agent37CubicIdentityClosure
import Brent.Paper2.Nonlinear.Agent34PhysicalUnitsEta

/-! Closed complementary-minor binding on the actual regular
chart, followed by its specialization to the original generic
ordered cover. The upstream C195-E identity is now a theorem. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent35CrossComplement
open PhysicalSource CubicBalance ActualCrossReduction ActualDonorCancellation
open PhysicalReference (rulingRatio)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem actualCommonPoly_both_closed {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (h g k : Fin 2)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (he : EtaDivisionData.etaDen b.physical≠0)
    (hq : (ActualCubic.chartCoeff b l m).ccd≠0) :
    (actualCommonPoly b h g k).map (Polynomial.evalRingHom l)=
      actualAxisFactor b l g • blockAt
        (Om b.physical*(leftMatrix b v l m h 0*fixedGauge b)) g k ∧
    (actualCommonPoly b h g k).map (Polynomial.evalRingHom m)=
      actualAxisFactor b m g • blockAt
        (Om b.physical*(rightMatrix b v l m h 1*fixedGauge b)) g k :=
  ⟨actualCommonPoly_eval_left o h g k hR hO he hq
    (Agent37CubicIdentity.actual_cubic_identity o hR hO),
    actualCommonPoly_eval_right o h g k hR hO he hq
    (Agent37CubicIdentity.actual_cubic_identity o.swapped hR hO)⟩

theorem actualCommonPoly_zero_of_cleared_closed
    {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (h g k : Fin 2)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (he : EtaDivisionData.etaDen b.physical≠0)
    (hq : (ActualCubic.chartCoeff b l m).ccd≠0)
    (hz : Agent26CrossBoundary.clearedAxis b l m h=0) :
    (actualCommonPoly b h g k).map (Polynomial.evalRingHom l)=0 :=
  actualCommonPoly_zero_of_cleared o h g k hR hO he hq
    (Agent37CubicIdentity.actual_cubic_identity o hR hO) hz

theorem actualCommonPoly_eval_det_weighted_closed
    {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (h g k : Fin 2)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (he : EtaDivisionData.etaDen b.physical≠0)
    (hq : (ActualCubic.chartCoeff b l m).ccd≠0) :
    (block (R b.physical 1) g).det •
      (actualCommonPoly b h g k).map (Polynomial.evalRingHom l)=
      (rulingD (rulingRatio b) l*(block (PhysicalReference.refR b l) g).det) •
        blockAt (Om b.physical*(leftMatrix b v l m h 0*fixedGauge b)) g k :=
  actualCommonPoly_eval_det_weighted o h g k hR hO he hq
    (Agent37CubicIdentity.actual_cubic_identity o hR hO)

end

section Generic
open Agent27RankSource (K base firstRoot secondRoot)
open Agent34PhysicalUnits
local instance : DecidableEq K := Classical.decEq K

theorem ordered_etaDen_nonzero : EtaDivisionData.etaDen base.physical≠0 := by
  rw [← EtaDivisionData.etaDen_binding]
  exact Agent34PhysicalUnits.eta_den_nonzero

/-- Both evaluations of the same actual degree-two matrix
polynomial, without any assumed physical identity or regularity
condition on the actual generic source. -/
theorem actual_generic_commonPoly (a c : K) (h g k : Fin 2) :
    (actualCommonPoly base h g k).map (Polynomial.evalRingHom firstRoot)=
      actualAxisFactor base firstRoot g • blockAt
        (Om base.physical*(leftMatrix base (orderedInput a c) firstRoot secondRoot h 0*
          fixedGauge base)) g k ∧
    (actualCommonPoly base h g k).map (Polynomial.evalRingHom secondRoot)=
      actualAxisFactor base secondRoot g • blockAt
        (Om base.physical*(rightMatrix base (orderedInput a c) firstRoot secondRoot h 1*
          fixedGauge base)) g k :=
  actualCommonPoly_both_closed (actual_openChart a c) h g k
    (receiver_reference 0) (omega_nonzero 0) ordered_etaDen_nonzero actual_ccd_nonzero

theorem actual_generic_commonPoly_factors (g : Fin 2) :
    actualAxisFactor base firstRoot g≠0 ∧ actualAxisFactor base secondRoot g≠0 :=
  ⟨actualAxisFactor_unit (actual_openChart 0 0) g,
    actualAxisFactor_unit (actual_openChart 0 0).swapped g⟩

end Generic
end Brent.Paper2.Nonlinear.Receiving.Agent35CrossComplement
