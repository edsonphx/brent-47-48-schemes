import Brent.Paper2.Nonlinear.FirstJetCrossData
import Brent.Paper2.Nonlinear.FirstJetPhysical

/-! Exact trace-slot bindings for the original cleared cross polynomial. -/
namespace Brent.Paper2.Nonlinear.Receiving.FirstJetCrossPolynomial
open scoped BigOperators
open PhysicalSource SourceAlternating GraphReflection
open DonorDivisionWords DonorDivisionPolynomial DonorDivisionBoundary
open FirstJetSlots FirstJetCoefficient
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- The direct numerator agrees exactly with the previously certified
four-slot trace numerator. All scalar variables are formal here. -/
theorem tw_binding (p : Base K) :
    12*tw p=p.s*p.r^2*FirstJetPhysical.TWtotal p := by
  rw [FirstJetPhysical.TWtotal_reorder,tw,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h0 := Wsum_slots p 0 i
  have h1 := Wsum_slots p 1 i
  change 12*Wsum p 0 i=p.s*p.r^2*Wtotal p 0 i at h0
  change 12*Wsum p 1 i=p.s*p.r^2*Wtotal p 1 i at h1
  linear_combination traceWeight p i*VN p 1 0*h0+
    traceWeight p i*VN p 1 1*h1

theorem traceN_binding (p : Base K) :
    12*traceN p=p.s*p.r^2*Ltotal p := by
  rw [traceN,FirstJetPhysical.Ltotal_binding,wd,scale_factor,tb]
  linear_combination (p.A*cgDen p)*tw_binding p

theorem traceD_binding (p : Base K) :
    12*traceD p=p.s*p.r^2*ellDen p := by
  unfold traceD wd tm ellDen
  rw [scale_factor]
  ring

end Brent.Paper2.Nonlinear.Receiving.FirstJetCrossPolynomial
