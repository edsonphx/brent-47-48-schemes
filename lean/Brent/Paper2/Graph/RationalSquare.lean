import Brent.Paper2.Graph.SimpleZero
import Mathlib.FieldTheory.RatFunc.Basic

namespace Brent.Paper2.Graph

open Polynomial
variable {K : Type*} [Field K]

/-- The simple-zero argument applied in the actual rational function
field, using its canonical coprime numerator and denominator. -/
theorem not_square_ratFunc (q : Polynomial K) (hq : q.eval 0 ≠ 0)
    (x : RatFunc K) :
    x^2 ≠ algebraMap (Polynomial K) (RatFunc K) (X*q) := by
  intro h
  let f := algebraMap (Polynomial K) (RatFunc K)
  have hd : f x.denom ≠ 0 := by
    intro hz
    exact RatFunc.denom_ne_zero x
      ((RatFunc.algebraMap_injective K) (by simpa [f] using hz))
  have hs : (f x.num / f x.denom)^2 = f (X*q) := by
    rw [RatFunc.num_div_denom]
    exact h
  rw [div_pow] at hs
  have he := (div_eq_iff (pow_ne_zero 2 hd)).mp hs
  have hp : x.num^2 = X*q*x.denom^2 := by
    apply RatFunc.algebraMap_injective K
    change f (x.num^2) = f (X*q*x.denom^2)
    simpa only [map_pow,map_mul] using he
  exact no_reduced_square q x.num x.denom hq
    (RatFunc.isCoprime_num_denom x) hp

end Brent.Paper2.Graph
