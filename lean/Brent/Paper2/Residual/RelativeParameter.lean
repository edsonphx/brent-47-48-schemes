import Brent.Paper2.Residual.RelativeDivisor
import Brent.Paper2.Residual.RationalNormal

/-! The raw five-minor used in the augmented chart and the transverse
parameter used by the rational moving-group certificate differ by
a nonzero scalar. Normalize before constructing divided references:
otherwise the marked moving C inverse would have the wrong scale. -/
namespace Brent.Paper2.Residual.RelativeParameter
open MvPowerSeries
open RelativePivotHull (Hull)
open RelativeAugmentedChart (h)
open RationalAnchor (I T normal normalReceiver flatten)
open Geometry.ActualReceiverMinor (minor)

def markedJet : Matrix I (Fin 64) (DualNumber Rat) :=
  fun i j => ⟨flatten (T 0) i j,flatten (normal 0) i j⟩

def truncatedJet : Matrix I (Fin 64) (DualNumber Rat) :=
  fun i j => ⟨flatten (T 0) i j,flatten normalReceiver i j⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- At rank four the differential of the selected five-minor only
sees its added zero row. Thus the full supplied normal and the
receiver normal used in the divided-reference certificate agree. -/
theorem jet_binding : (minor markedJet).snd=(minor truncatedJet).snd := by decide

def normalScale : Rat := (minor markedJet).snd

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem normalScale_nonzero : normalScale≠0 := by decide +kernel

noncomputable def parameter : Hull :=
  C normalScale⁻¹ * RelativeTarget.solution h

theorem parameter_scale :
    parameter * C normalScale=RelativeTarget.solution h := by
  unfold parameter
  calc
    _ = (C normalScale⁻¹ * C normalScale)*RelativeTarget.solution h := by ring
    _ = _ := by rw [← map_mul,inv_mul_cancel₀ normalScale_nonzero,map_one,one_mul]

theorem parameter_nonzero : parameter≠0 := by
  intro hp
  have hz := parameter_scale
  rw [hp,zero_mul] at hz
  exact RelativeDivisor.transverse_nonzero hz.symm

theorem parameter_mark : constantCoeff parameter=0 := by
  rw [parameter,map_mul,RelativeTarget.solution_h,constantCoeff_X,mul_zero]

/-- The normalized parameter defines exactly the same divisor. -/
theorem factor (s : RelativeDivisor.CompatibleSource) :
    ∃ e : Fin 84 → Hull, ∀ i, RelativeDivisor.residual i=parameter*e i := by
  obtain ⟨e,he⟩ := RelativeDivisor.factor s
  refine ⟨fun i => C normalScale*e i,?_⟩
  intro i
  rw [← mul_assoc,parameter_scale,he]

end Brent.Paper2.Residual.RelativeParameter
