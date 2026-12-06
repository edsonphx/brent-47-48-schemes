import Brent.Paper2.Nonlinear.CommonGauge

namespace Brent.Paper2.Nonlinear.OriginalTotal
open scoped BigOperators
open OriginalFrames PhysicalSource
variable {K : Type*} [Field K] [CharZero K]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem lower_binding (A T s r c : K) (u : GaugeOpen A T s r c)
    (h : Fin 4) (i j : Fin 8) :
    gaugedLower A T s r c h i j=lower A T c h i j := by
  have hsr : r+s≠0 := by simpa [add_comm] using u.sr
  have hrs : r*s+1≠0 := by simpa [mul_comm,add_comm] using u.sr1
  have hsr' : s*r+1≠0 := by simpa [add_comm] using u.sr1
  fin_cases h <;> fin_cases i <;> fin_cases j <;>
    simp [gaugedLower,diagonalG,diagonalC,sign,pencil,parityA,parityB,parityC,
      parityA1,parityB1,parityC1,graph_d A T s r c u,graph_e A T s r c u,
      graph_n A T s r c u,graphModuli,lower,lowerRow,Fin.sum_univ_succ] <;>
    field_simp [u.A,u.T,u.A1,u.s,u.r,u.sr,u.sr1,u.k,u.c,hsr,hrs,hsr'] <;> ring

end Brent.Paper2.Nonlinear.OriginalTotal
