import Brent.Paper2.Spectral.CanonicalTarget2CompactProducts
import Brent.Paper2.Spectral.CanonicalTarget2CompactAlgebra

namespace Brent.Paper2.Spectral.CanonicalTargets
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem commutation2 (A T s r : K) (hu : unitOpen A T s r 2)
    (i j : Fin 3) :
    Commute (normalized A T s r 2 i) (normalized A T s r 2 j) := by
  exact commutation_of_polynomial A T s r 2 (CompactTwo.D A T s r)
    (CompactTwo.numerator A T s r) (CompactTwo.normalized_eq A T s r hu)
    (CompactTwo.polynomial_commutation A T s r) i j

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem words2 (A T s r : K) (hu : unitOpen A T s r 2) (j : Fin 3) :
    denom A T s r 2 • extraWord A T s r 2 j=
      ∑ i : Fin 3,relation A T s r 2 i j • baseWord A T s r 2 i := by
  exact words_of_polynomial A T s r 2 (CompactTwo.D A T s r)
    (CompactTwo.numerator A T s r) (CompactTwo.D_ne_zero A T s r hu)
    (CompactTwo.normalized_eq A T s r hu) (CompactTwo.polynomial_words A T s r) j

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem trace2 (A T s r : K) (hu : unitOpen A T s r 2) :
    (normalized A T s r 2 0*grading).trace=0 := by
  exact trace_of_polynomial A T s r 2 (CompactTwo.D A T s r)
    (CompactTwo.numerator A T s r) (CompactTwo.normalized_eq A T s r hu)
    (CompactTwo.polynomial_trace A T s r)

end Brent.Paper2.Spectral.CanonicalTargets
