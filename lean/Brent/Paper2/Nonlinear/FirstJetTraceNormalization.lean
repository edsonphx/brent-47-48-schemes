import Brent.Paper2.Nonlinear.FirstJetTraceEta

/-! Cancellation of the original first-jet coefficient quotient on the graph
open. The remaining denominator may vanish; the field's total inverse is
retained in that case. No source coordinate or ruling denominator is cancelled. -/
namespace Brent.Paper2.Nonlinear.Receiving.FirstJetTraceNormalization
open PhysicalSource GraphReflection DonorDivisionBoundary
open FirstJetSlots FirstJetCoefficient FirstJetTraceEta
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem denominator_factor (p : Base K) :
    ellDen p=(24*scale0 p*traceM p*xN p)*
      (2*p.A^2*(p.z+1)*(lvN p+F p*(p.z+1))) := by
  unfold ellDen ratioD RulingDeterminant.ratioDen
  ring

/-- Cancel only graph factors already forced to be units. The remaining
trace normalization denominator is allowed to be zero. -/
theorem coefficient_quotient (b : GraphBase K) (u : GraphOpen b) :
    Ltotal b.physical/ellDen b.physical=
      F b.physical*etaLinearForm b.physical/
        (2*b.A^2*(b.z+1)*(lvN b.physical+F b.physical*(b.z+1))) := by
  let p := b.physical
  have hs : scale0 p≠0 := by
    simp [scale0,u.physical.A,u.physical.T,u.physical.z,u.physical.z2,
      u.physical.w,u.physical.wz,u.physical.G]
  have hm : traceM p≠0 := FirstJetTraceFactors.traceM_nonzero b u
  have hx : xN p≠0 := xN_ne b u
  have hC : 24*scale0 p*traceM p*xN p≠0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hs) hm) hx
  change Ltotal p/ellDen p=F p*etaLinearForm p/
    (2*p.A^2*(p.z+1)*(lvN p+F p*(p.z+1)))
  rw [denominator_factor,Ltotal_factor]
  have hnum : 24*scale0 p*traceM p*F p*xN p*etaLinearForm p=
      (24*scale0 p*traceM p*xN p)*(F p*etaLinearForm p) := by ring
  rw [hnum]
  by_cases hD : 2*p.A^2*(p.z+1)*(lvN p+F p*(p.z+1))=0
  · simp only [hD,mul_zero,div_zero]
  · field_simp [hC,hD] <;> ring

end Brent.Paper2.Nonlinear.Receiving.FirstJetTraceNormalization
