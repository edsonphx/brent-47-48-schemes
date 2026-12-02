import Mathlib.Algebra.DualNumber

/-! The product rule for rows of the actual moving odd operator.
After its constant coefficient vector vanishes, differentiating a row
requires only the constant operator and the coefficient tangent. -/
namespace Brent.Paper2.Nonlinear.Receiving.OddGraphJetRows
open scoped BigOperators
variable {K I : Type*} [Field K] [Fintype I]

theorem tangent_sum (w a : I → DualNumber K)
    (hw : ∀ i,(w i).fst=0) (hz : ∑ i,w i*a i=0) :
    ∑ i,(w i).snd*(a i).fst=0 := by
  have ht := congrArg (fun x : DualNumber K => x.snd) hz
  simpa only [TrivSqZeroExt.snd_sum,TrivSqZeroExt.snd_zero,
    DualNumber.snd_mul,hw,zero_mul,zero_add] using ht

end Brent.Paper2.Nonlinear.Receiving.OddGraphJetRows
