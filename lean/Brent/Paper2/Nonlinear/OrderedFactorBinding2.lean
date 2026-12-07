import Brent.Paper2.Nonlinear.OrderedFactorBinding

namespace Brent.Paper2.Nonlinear.OriginalFrames
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem binding2 (v : Moduli K) (u : UnitOpen v) (g : Fin 2)
    (s i : Fin 8) :
    orderedFactor v g s 2 i*sectionEval v (ActualCore.den (slot g s 2 i))=
      sectionEval v (ActualCore.num (slot g s 2 i)) := by
  rw [sectionEval_reduced v u,sectionEval_reduced v u]
  fin_cases g <;> fin_cases s <;> fin_cases i <;>
    simp [orderedFactor,frame,frame2,parityFactor,parityA,parityB,parityC,
      parityC0,parityC1,slot,groups,mode,ActualCore.den,ActualCore.num,ActualCore.pair,
      ActualCore.table,ActualCore.index,ActualCore.modeIndex,ActualCore.poly,
      Fin.sum_univ_succ,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X'] <;>
    field_simp [u.a,u.a2,u.b,u.c,u.r,u.q,u.d,u.e,u.n] <;>
    simp [d,e,n] <;> ring

end Brent.Paper2.Nonlinear.OriginalFrames
