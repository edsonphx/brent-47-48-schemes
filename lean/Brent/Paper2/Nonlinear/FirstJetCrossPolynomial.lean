import Brent.Paper2.Nonlinear.FirstJetCrossTrace
import Brent.Paper2.Nonlinear.FirstJetCrossParity
import Brent.Paper2.Nonlinear.FirstJetCrossClosure

/-! The original first-order cross equations in the original integer polynomial
gauge. The bounded remainder certificates retain all four graph variables,
and separate quartic interpolation covers the complete two-variable source.
The original public entry statements are preserved. -/
namespace Brent.Paper2.Nonlinear.Receiving.FirstJetCrossPolynomial
open scoped BigOperators
open PhysicalSource SourceAlternating GraphReflection
open DonorDivisionWords DonorDivisionPolynomial DonorDivisionBoundary
open FirstJetSlots FirstJetCoefficient
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem cert_000 (p : Base K) (g : Fin 2) :
    crossPolynomial p 0 g 0 0=0 := by
  exact FirstJetCrossRemainder.crossPolynomial_zero p 0 g 0 0

theorem cert_001 (p : Base K) (g : Fin 2) :
    crossPolynomial p 0 g 0 1=0 := by
  exact FirstJetCrossRemainder.crossPolynomial_zero p 0 g 0 1

theorem cert_002 (p : Base K) (g : Fin 2) :
    crossPolynomial p 0 g 0 2=0 := by
  exact FirstJetCrossRemainder.crossPolynomial_zero p 0 g 0 2

theorem cert_003 (p : Base K) (g : Fin 2) :
    crossPolynomial p 0 g 0 3=0 := by
  exact FirstJetCrossRemainder.crossPolynomial_zero p 0 g 0 3

theorem cert_010 (p : Base K) (g : Fin 2) :
    crossPolynomial p 0 g 1 0=0 := by
  exact FirstJetCrossRemainder.crossPolynomial_zero p 0 g 1 0

theorem cert_011 (p : Base K) (g : Fin 2) :
    crossPolynomial p 0 g 1 1=0 := by
  exact FirstJetCrossRemainder.crossPolynomial_zero p 0 g 1 1

theorem cert_012 (p : Base K) (g : Fin 2) :
    crossPolynomial p 0 g 1 2=0 := by
  exact FirstJetCrossRemainder.crossPolynomial_zero p 0 g 1 2

theorem cert_013 (p : Base K) (g : Fin 2) :
    crossPolynomial p 0 g 1 3=0 := by
  exact FirstJetCrossRemainder.crossPolynomial_zero p 0 g 1 3

theorem cert_020 (p : Base K) (g : Fin 2) :
    crossPolynomial p 0 g 2 0=0 := by
  exact FirstJetCrossRemainder.crossPolynomial_zero p 0 g 2 0

theorem cert_021 (p : Base K) (g : Fin 2) :
    crossPolynomial p 0 g 2 1=0 := by
  exact FirstJetCrossRemainder.crossPolynomial_zero p 0 g 2 1

theorem cert_022 (p : Base K) (g : Fin 2) :
    crossPolynomial p 0 g 2 2=0 := by
  exact FirstJetCrossRemainder.crossPolynomial_zero p 0 g 2 2

theorem cert_023 (p : Base K) (g : Fin 2) :
    crossPolynomial p 0 g 2 3=0 := by
  exact FirstJetCrossRemainder.crossPolynomial_zero p 0 g 2 3

theorem cert_030 (p : Base K) (g : Fin 2) :
    crossPolynomial p 0 g 3 0=0 := by
  exact FirstJetCrossRemainder.crossPolynomial_zero p 0 g 3 0

theorem cert_031 (p : Base K) (g : Fin 2) :
    crossPolynomial p 0 g 3 1=0 := by
  exact FirstJetCrossRemainder.crossPolynomial_zero p 0 g 3 1

theorem cert_032 (p : Base K) (g : Fin 2) :
    crossPolynomial p 0 g 3 2=0 := by
  exact FirstJetCrossRemainder.crossPolynomial_zero p 0 g 3 2

theorem cert_033 (p : Base K) (g : Fin 2) :
    crossPolynomial p 0 g 3 3=0 := by
  exact FirstJetCrossRemainder.crossPolynomial_zero p 0 g 3 3

theorem cert_100 (p : Base K) (g : Fin 2) :
    crossPolynomial p 1 g 0 0=0 := by
  exact FirstJetCrossRemainder.crossPolynomial_zero p 1 g 0 0

theorem cert_101 (p : Base K) (g : Fin 2) :
    crossPolynomial p 1 g 0 1=0 := by
  exact FirstJetCrossRemainder.crossPolynomial_zero p 1 g 0 1

theorem cert_102 (p : Base K) (g : Fin 2) :
    crossPolynomial p 1 g 0 2=0 := by
  exact FirstJetCrossRemainder.crossPolynomial_zero p 1 g 0 2

theorem cert_103 (p : Base K) (g : Fin 2) :
    crossPolynomial p 1 g 0 3=0 := by
  exact FirstJetCrossRemainder.crossPolynomial_zero p 1 g 0 3

theorem cert_110 (p : Base K) (g : Fin 2) :
    crossPolynomial p 1 g 1 0=0 := by
  exact FirstJetCrossRemainder.crossPolynomial_zero p 1 g 1 0

theorem cert_111 (p : Base K) (g : Fin 2) :
    crossPolynomial p 1 g 1 1=0 := by
  exact FirstJetCrossRemainder.crossPolynomial_zero p 1 g 1 1

theorem cert_112 (p : Base K) (g : Fin 2) :
    crossPolynomial p 1 g 1 2=0 := by
  exact FirstJetCrossRemainder.crossPolynomial_zero p 1 g 1 2

theorem cert_113 (p : Base K) (g : Fin 2) :
    crossPolynomial p 1 g 1 3=0 := by
  exact FirstJetCrossRemainder.crossPolynomial_zero p 1 g 1 3

theorem cert_120 (p : Base K) (g : Fin 2) :
    crossPolynomial p 1 g 2 0=0 := by
  exact FirstJetCrossRemainder.crossPolynomial_zero p 1 g 2 0

theorem cert_121 (p : Base K) (g : Fin 2) :
    crossPolynomial p 1 g 2 1=0 := by
  exact FirstJetCrossRemainder.crossPolynomial_zero p 1 g 2 1

theorem cert_122 (p : Base K) (g : Fin 2) :
    crossPolynomial p 1 g 2 2=0 := by
  exact FirstJetCrossRemainder.crossPolynomial_zero p 1 g 2 2

theorem cert_123 (p : Base K) (g : Fin 2) :
    crossPolynomial p 1 g 2 3=0 := by
  exact FirstJetCrossRemainder.crossPolynomial_zero p 1 g 2 3

theorem cert_130 (p : Base K) (g : Fin 2) :
    crossPolynomial p 1 g 3 0=0 := by
  exact FirstJetCrossRemainder.crossPolynomial_zero p 1 g 3 0

theorem cert_131 (p : Base K) (g : Fin 2) :
    crossPolynomial p 1 g 3 1=0 := by
  exact FirstJetCrossRemainder.crossPolynomial_zero p 1 g 3 1

theorem cert_132 (p : Base K) (g : Fin 2) :
    crossPolynomial p 1 g 3 2=0 := by
  exact FirstJetCrossRemainder.crossPolynomial_zero p 1 g 3 2

theorem cert_133 (p : Base K) (g : Fin 2) :
    crossPolynomial p 1 g 3 3=0 := by
  exact FirstJetCrossRemainder.crossPolynomial_zero p 1 g 3 3

theorem cross_zero (p : Base K) (h g : Fin 2) (i j : Fin 4) :
    crossPolynomial p h g i j=0 := by
  fin_cases h <;> fin_cases i <;> fin_cases j <;>
    first | exact cert_000 p g
    | exact cert_001 p g
    | exact cert_002 p g
    | exact cert_003 p g
    | exact cert_010 p g
    | exact cert_011 p g
    | exact cert_012 p g
    | exact cert_013 p g
    | exact cert_020 p g
    | exact cert_021 p g
    | exact cert_022 p g
    | exact cert_023 p g
    | exact cert_030 p g
    | exact cert_031 p g
    | exact cert_032 p g
    | exact cert_033 p g
    | exact cert_100 p g
    | exact cert_101 p g
    | exact cert_102 p g
    | exact cert_103 p g
    | exact cert_110 p g
    | exact cert_111 p g
    | exact cert_112 p g
    | exact cert_113 p g
    | exact cert_120 p g
    | exact cert_121 p g
    | exact cert_122 p g
    | exact cert_123 p g
    | exact cert_130 p g
    | exact cert_131 p g
    | exact cert_132 p g
    | exact cert_133 p g

end Brent.Paper2.Nonlinear.Receiving.FirstJetCrossPolynomial
