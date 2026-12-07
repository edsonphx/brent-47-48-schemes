import Brent.Paper2.Nonlinear.OrderedFactorBinding0
import Brent.Paper2.Nonlinear.OrderedFactorBinding1
import Brent.Paper2.Nonlinear.OrderedFactorBinding2

namespace Brent.Paper2.Nonlinear.OriginalFrames
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]

theorem binding (v : Moduli K) (u : UnitOpen v) (g : Fin 2)
    (s : Fin 8) (m : Fin 3) (i : Fin 8) :
    orderedFactor v g s m i*sectionEval v (ActualCore.den (slot g s m i))=
      sectionEval v (ActualCore.num (slot g s m i)) := by
  fin_cases m
  · exact binding0 v u g s i
  · exact binding1 v u g s i
  · exact binding2 v u g s i

theorem ordered_eq (v : Moduli K) (u : UnitOpen v)
    (g : Fin 2) (s : Fin 8) (m : Fin 3) (i : Fin 8)
    (hu : sectionEval v (ActualCore.den (slot g s m i))≠0) :
    orderedFactor v g s m i=sectionFactor v (groups g s) (mode m) i := by
  apply (eq_div_iff hu).mpr
  exact binding v u g s m i

theorem marked_open : UnitOpen mark := by
  constructor <;> decide

theorem marked_sectionBase : sectionBase mark=(fun _ : Fin 5 => (1 : Rat)) := by
  funext i
  fin_cases i <;> decide

theorem marked_sectionEval (p : MvPolynomial (Fin 5) Rat) :
    sectionEval mark p=MvPolynomial.eval (fun _ : Fin 5 => (1 : Rat)) p := by
  have h : sectionEval mark=MvPolynomial.eval (fun _ : Fin 5 => (1 : Rat)) := by
    ext i
    simp [sectionEval,marked_sectionBase]
  rw [h]

theorem marked_ordered_eq (g : Fin 2) (s : Fin 8) (m : Fin 3) (i : Fin 8) :
    orderedFactor mark g s m i=ActualCore.markFactor (slot g s m i) := by
  have hu : sectionEval mark (ActualCore.den (slot g s m i))≠0 := by
    rw [marked_sectionEval]
    exact ActualCore.den_at_mark _
  apply mul_right_cancel₀ hu
  rw [binding mark marked_open,marked_sectionEval,ActualCore.eval_num,marked_sectionEval]
  
end Brent.Paper2.Nonlinear.OriginalFrames
