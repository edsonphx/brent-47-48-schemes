import Brent.Paper2.Nonlinear.CommonGauge

namespace Brent.Paper2.Nonlinear.OriginalTotal
open scoped BigOperators
open OriginalFrames PhysicalSource
variable {K : Type*} [Field K] [CharZero K]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper_binding3 (A T s r c z w : K) (u : GaugeOpen A T s r c)
    (i j : Fin 8) :
    gaugedUpper A T s r c 3 i j=upper ⟨A,T,s,r,z,w⟩ 3 i j := by
  have hsr : r+s≠0 := by simpa [add_comm] using u.sr
  have hrs : r*s+1≠0 := by simpa [mul_comm,add_comm] using u.sr1
  have hsr' : s*r+1≠0 := by simpa [add_comm] using u.sr1
  fin_cases i <;> fin_cases j <;>
    simp [gaugedUpper,diagonalG,diagonalC,sign,pencil,parityA,parityB,parityC,
      parityA0,parityB0,parityC0,graph_d A T s r c u,graph_e A T s r c u,
      graph_n A T s r c u,graphModuli,upper,graded,H,Hpoly,H0,H1,PhysicalSource.flip,flipT,
      sourceDen,PhysicalSource.k,oddSign,columnSign,Fin.sum_univ_succ] <;>
    field_simp [u.A,u.T,u.A1,u.s,u.r,u.sr,u.sr1,u.k,u.c,hsr,hrs,hsr'] <;> ring

end Brent.Paper2.Nonlinear.OriginalTotal
