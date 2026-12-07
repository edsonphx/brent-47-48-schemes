import Brent.Paper2.Nonlinear.FirstJetCrossRemainderBinding
import Brent.Paper2.Nonlinear.FirstJetCrossRemainder

/-! The original first-jet cross polynomial from exact source interpolation
and graph-polynomial certificates. Source parity supplies the lower block.
Only the fixed integer twelve is cancelled. -/
namespace Brent.Paper2.Nonlinear.Receiving.FirstJetCrossRemainder
open PhysicalSource FirstJetCrossQuotient FirstJetCrossPolynomial
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem crossQuotient_upper_zero (p : Base K) (h : Fin 2) (i j : Fin 4) :
    crossQuotient p h 0 i j=0 := by
  rw [quotient_factor,remainder_zero,mul_zero]

theorem crossPolynomial_upper_zero (p : Base K) (h : Fin 2) (i j : Fin 4) :
    crossPolynomial p h 0 i j=0 :=
  cross_zero_of_quotient p h 0 i j (crossQuotient_upper_zero p h i j)

theorem crossPolynomial_zero (p : Base K) (h g : Fin 2) (i j : Fin 4) :
    crossPolynomial p h g i j=0 :=
  cross_zero_of_upper h i j (fun q => crossPolynomial_upper_zero q h i j) p g

end Brent.Paper2.Nonlinear.Receiving.FirstJetCrossRemainder
