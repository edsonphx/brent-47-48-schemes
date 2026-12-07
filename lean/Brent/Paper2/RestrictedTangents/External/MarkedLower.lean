import Brent.Paper2.RestrictedTangents.External.ModularLower
import Brent.Paper2.RestrictedTangents.External.QuarterKernelChecks
import Brent.Paper2.RestrictedTangents.External.TwoKernelChecks
import Brent.Paper2.RestrictedTangents.External.Ambient.Quarter.Checks
import Brent.Paper2.RestrictedTangents.External.Ambient.Two.Checks

/-! Concrete source-bound modular lower bounds at the original
integer-scaled LWH marks. All rank and nullspace premises are filled
by the bounded certificate modules. -/
namespace Brent.Paper2.RestrictedTangents.External
open Brent.PackedRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace QuarterLower

theorem nonzero_gauge :
    ∀ z, gaugeFactor QuarterKernel.source QuarterBasis.gauge z ≠ 0 := by
  decide +kernel

/-- The mask is checked against the actual coordinate gauge, not trusted. -/
private def gaugeMask : Nat := 0x200002000000010001000002000001000001000001000000010001000000010001000001000008000000020001000000010001000000100002000000100002000000200002000000020001000000010001000001000004000000020001000000010001000000010002000002000008000000020001000000010004000000020002000002000001000000010001000000010001000000100008000000010001000002000004000000100001000000010002000000100001000000020001000000010001000000020001000001000004000000010004000000010002000000200001000000020001000000010004000000010001000000200008000000200001000000010001000002000004000000020004000000020001000001000001

private theorem gaugeMask_binding :
    ∀ z : ScalingIndex, gaugeMask.testBit (gaugeCoord QuarterBasis.gauge z).val = true := by
  decide +kernel

private theorem gaugeMask_zero :
    ∀ i : Fin 55, supportMask (QuarterBasis.vector i) &&& gaugeMask = 0 := by
  decide +kernel

theorem zero_gauge :
    ∀ i z, basisVector QuarterBasis.vector (gaugeCoord QuarterBasis.gauge z) = 0 := by
  intro i z
  exact value_zero_on_mask (QuarterBasis.vector i) gaugeMask
    (gaugeCoord QuarterBasis.gauge z).val (gaugeMask_zero i) (gaugeMask_binding z)

theorem kernel_span :
    Submodule.span F3 (Set.range
      (fullVector QuarterKernel.source QuarterBasis.gauge QuarterBasis.vector)) =
        actualKernel QuarterKernel.source :=
  full_span QuarterKernel.source QuarterBasis.gauge QuarterBasis.vector
    nonzero_gauge zero_gauge QuarterKernel.independent QuarterKernel.members
    Ambient.Quarter.ambient_rank

theorem small_support_in_scaling_core (v : Ambient)
    (hv : v ∈ actualKernel QuarterKernel.source)
    (hsmall : (numberedSupport v).card < 16) :
    v ∈ knownScalingCore QuarterKernel.source QuarterBasis.gauge := by
  by_contra hn
  have h := modular_support_lower QuarterKernel.source QuarterBasis.gauge
    QuarterBasis.vector nonzero_gauge zero_gauge kernel_span
    QuarterCover.stationary_forces_zero v hv hn
  omega

theorem lower_bound (v : Ambient)
    (hv : v ∈ actualKernel QuarterKernel.source)
    (hn : v ∉ knownScalingCore QuarterKernel.source QuarterBasis.gauge) :
    16 ≤ (numberedSupport v).card :=
  modular_support_lower QuarterKernel.source QuarterBasis.gauge
    QuarterBasis.vector nonzero_gauge zero_gauge kernel_span
    QuarterCover.stationary_forces_zero v hv hn

end QuarterLower

namespace TwoLower

theorem nonzero_gauge :
    ∀ z, gaugeFactor TwoKernel.source TwoBasis.gauge z ≠ 0 := by
  decide +kernel

/-- The mask is checked against the actual coordinate gauge, not trusted. -/
private def gaugeMask : Nat := 0x200002000000010001000001000001000001000001000000010001000000010001000001000008000000020001000000010001000000100002000000100002000000100002000000020001000000010001000001000004000000020001000000010001000000010002000002000008000000020001000000010004000000020002000001000001000000010001000000010001000000100008000000010001000002000004000000100001000000010002000000100001000000020001000000010001000000020001000001000004000000010004000000010002000000200001000000010001000000010004000000010001000000200008000000200001000000010001000002000004000000020004000000020001000001000001

private theorem gaugeMask_binding :
    ∀ z : ScalingIndex, gaugeMask.testBit (gaugeCoord TwoBasis.gauge z).val = true := by
  decide +kernel

private theorem gaugeMask_zero :
    ∀ i : Fin 55, supportMask (TwoBasis.vector i) &&& gaugeMask = 0 := by
  decide +kernel

theorem zero_gauge :
    ∀ i z, basisVector TwoBasis.vector (gaugeCoord TwoBasis.gauge z) = 0 := by
  intro i z
  exact value_zero_on_mask (TwoBasis.vector i) gaugeMask
    (gaugeCoord TwoBasis.gauge z).val (gaugeMask_zero i) (gaugeMask_binding z)

theorem kernel_span :
    Submodule.span F3 (Set.range
      (fullVector TwoKernel.source TwoBasis.gauge TwoBasis.vector)) =
        actualKernel TwoKernel.source :=
  full_span TwoKernel.source TwoBasis.gauge TwoBasis.vector
    nonzero_gauge zero_gauge TwoKernel.independent TwoKernel.members
    Ambient.Two.ambient_rank

theorem small_support_in_scaling_core (v : Ambient)
    (hv : v ∈ actualKernel TwoKernel.source)
    (hsmall : (numberedSupport v).card < 16) :
    v ∈ knownScalingCore TwoKernel.source TwoBasis.gauge := by
  by_contra hn
  have h := modular_support_lower TwoKernel.source TwoBasis.gauge
    TwoBasis.vector nonzero_gauge zero_gauge kernel_span
    TwoCover.stationary_forces_zero v hv hn
  omega

theorem lower_bound (v : Ambient)
    (hv : v ∈ actualKernel TwoKernel.source)
    (hn : v ∉ knownScalingCore TwoKernel.source TwoBasis.gauge) :
    16 ≤ (numberedSupport v).card :=
  modular_support_lower TwoKernel.source TwoBasis.gauge
    TwoBasis.vector nonzero_gauge zero_gauge kernel_span
    TwoCover.stationary_forces_zero v hv hn

end TwoLower

end Brent.Paper2.RestrictedTangents.External

#print axioms Brent.Paper2.RestrictedTangents.External.QuarterLower.lower_bound
#print axioms Brent.Paper2.RestrictedTangents.External.TwoLower.lower_bound
#print axioms Brent.Paper2.RestrictedTangents.External.QuarterLower.small_support_in_scaling_core
#print axioms Brent.Paper2.RestrictedTangents.External.TwoLower.small_support_in_scaling_core
