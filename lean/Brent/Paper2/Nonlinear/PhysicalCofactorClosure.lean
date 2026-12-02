import Brent.Paper2.Nonlinear.SpectralCofactorUnitRelations
import Brent.Paper2.Nonlinear.SpectralGauge
import Brent.Paper2.Nonlinear.FixedRulingPolarization

/-! Original physical cofactor closure through the compact source-frame
certificates. The chart and theorem statement are unchanged. -/
namespace Brent.Paper2.Nonlinear.Receiving.SpectralCofactor
open PhysicalSource CubicBalance SourceAlternating
open SpectralCofactorSource SpectralGauge
open RulingDeterminant
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- The ratio used here is the actual graph ruling, rather than
an auxiliary root fitted to a cofactor evaluation. -/
theorem physical_cofactor_closure {b : GraphBase K} {v : Input K} {l m : K}
    (o : ActualCrossReduction.OpenChart b v l m) :
    physicalCoeff b 0 2=(cg b.physical+PhysicalReference.rulingRatio b*b.A)*
      physicalCoeff b 0 3 ∧
    physicalCoeff b 1 3=PhysicalReference.rulingRatio b*physicalCoeff b 0 3 := by
  let p := b.physical
  let t := PhysicalReference.rulingRatio b
  have hd := donorRefUnit b o.graph.physical o.donor
  have hc := ActualRulingRatio.cgDen_ne b o.graph
  have hn := FixedRulingPolarization.ratio_den_unit b o.graph o.ec
  have hr := FixedRulingPolarization.ratio_binding b o.graph t
    (ActualDonorCancellation.actual_boundary_ratio b o.graph o.donor o.ruling o.p0)
  have hg : cg p*cgDen p=cgNum p := by
    rw [ActualRulingRatio.cg_binding]
    exact div_mul_cancel₀ _ hc
  have h1 := cleared_c_of_units p o.graph.physical o.r
  rw [← hr] at h1
  have h1' : rawCoeff p 1 3=t*rawCoeff p 0 3 := by
    apply mul_left_cancel₀ hn
    linear_combination h1
  have h0 := cleared_a_of_units p o.graph.physical o.r
  rw [← hr,← hg] at h0
  have h0' : rawCoeff p 0 2=(cg p+t*p.A)*rawCoeff p 0 3 := by
    apply mul_left_cancel₀ (mul_ne_zero hc hn)
    linear_combination h0
  constructor
  · rw [physical_coeff_gauge b o.graph.physical hd hc o.r 0 2,
      physical_coeff_gauge b o.graph.physical hd hc o.r 0 3]
    change commonScale p*rawCoeff p 0 2=(cg p+t*p.A)*
      (commonScale p*rawCoeff p 0 3)
    rw [h0']
    ring
  · rw [physical_coeff_gauge b o.graph.physical hd hc o.r 1 3,
      physical_coeff_gauge b o.graph.physical hd hc o.r 0 3]
    change commonScale p*rawCoeff p 1 3=t*(commonScale p*rawCoeff p 0 3)
    rw [h1']
    ring


end Brent.Paper2.Nonlinear.Receiving.SpectralCofactor
