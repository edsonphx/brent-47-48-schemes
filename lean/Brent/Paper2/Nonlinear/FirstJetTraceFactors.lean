import Brent.Paper2.Nonlinear.FirstJetCoefficient

/-! Factored graph scalars for the original first-jet trace selector.
The four physical graph coordinates remain independent. The trace
denominator is forced by the existing common trace unit. -/
namespace Brent.Paper2.Nonlinear.Receiving.FirstJetTraceFactors
open scoped BigOperators
open PhysicalSource GraphReflection DonorDivisionBoundary
open FirstJetSlots FirstJetCoefficient
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem traceM_factor (p : Base K) :
    traceM p=32*p.A^2*p.T^2*(p.A+1)*k p*p.w^3*(p.w+p.z)*G p*
      p.z*(p.z+1)*(p.z+2)^2*(p.A-p.T)*(p.T+1) := by
  simp [traceM,traceWeight,m,VN,aN,bN,F,hn,dn,BN,tr,det,
    G,G0,k,W,PhysicalSource.L,Matrix.add_apply,Matrix.smul_apply,
    Matrix.one_apply,smul_eq_mul,Fin.sum_univ_four] <;> ring

theorem traceB_factor (p : Base K) :
    traceB p= -(4*p.A*p.T*(p.A+1)*k p*p.w^2*(p.z+2)^2*
      (p.A-p.T)*(p.T+1))*VN p 1 1 := by
  simp [traceB,traceWeight,m,G,G0,k,W,PhysicalSource.L,
    Fin.sum_univ_four] <;> ring

/-- The existing physical graph open already forces the trace denominator. -/
theorem traceM_nonzero (b : GraphBase K) (u : GraphOpen b) :
    traceM b.physical≠0 := by
  have hk : k b.physical≠0 := u.physical.k
  have hAT : b.physical.A-b.physical.T≠0 := u.minus
  have hT : b.physical.T+1≠0 := u.Tp
  rw [traceM_factor]
  simp [u.physical.A,u.physical.T,u.physical.A1,hk,u.physical.w,
    u.physical.wz,u.physical.G,u.physical.z,u.physical.z1,u.physical.z2,hAT,hT]

theorem traceM_nonzero_of_traceCommon (p : Base K) (u : UnitOpen p)
    (hc : traceCommon p≠0) : traceM p≠0 := by
  have hAT : p.A-p.T≠0 := by
    intro h
    apply hc
    simp [traceCommon,h]
  have hT : p.T+1≠0 := by
    intro h
    apply hc
    simp [traceCommon,h]
  rw [traceM_factor]
  simp [u.A,u.T,u.A1,u.k,u.w,u.wz,u.G,u.z,u.z1,u.z2,hAT,hT]

end Brent.Paper2.Nonlinear.Receiving.FirstJetTraceFactors
