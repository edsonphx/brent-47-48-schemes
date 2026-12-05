import Brent.Paper2.Caldrix.External.ModularLower
import Brent.Paper2.Caldrix.External.QuarterKernelChecks
import Brent.Paper2.Caldrix.External.TwoKernelChecks
import Brent.Paper2.Caldrix.External.Ambient.Quarter.Checks
import Brent.Paper2.Caldrix.External.Ambient.Two.Checks

/-! Concrete source-bound modular lower bounds at the original
integer-scaled LWH marks. All rank and nullspace premises are filled
by the bounded certificate modules. -/
namespace Brent.Paper2.Caldrix.External
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace QuarterLower

theorem nonzero_gauge :
    ∀ z, gaugeFactor QuarterKernel.source QuarterBasis.gauge z ≠ 0 := by
  decide +kernel

theorem zero_gauge :
    ∀ i z, basisVector QuarterBasis.vector (gaugeCoord QuarterBasis.gauge z) = 0 := by
  decide +kernel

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

theorem zero_gauge :
    ∀ i z, basisVector TwoBasis.vector (gaugeCoord TwoBasis.gauge z) = 0 := by
  decide +kernel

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

end Brent.Paper2.Caldrix.External

#print axioms Brent.Paper2.Caldrix.External.QuarterLower.lower_bound
#print axioms Brent.Paper2.Caldrix.External.TwoLower.lower_bound
#print axioms Brent.Paper2.Caldrix.External.QuarterLower.small_support_in_scaling_core
#print axioms Brent.Paper2.Caldrix.External.TwoLower.small_support_in_scaling_core
