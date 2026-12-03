import Brent.Paper2.Spectral.CanonicalTarget1CompactProducts
import Brent.Paper2.Spectral.CanonicalTarget1CompactAlgebra

namespace Brent.Paper2.Spectral.CanonicalTargets
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem commutation1 (A T s r : K) (hu : unitOpen A T s r 1)
    (i j : Fin 3) :
    Commute (normalized A T s r 1 i) (normalized A T s r 1 j) := by
  exact commutation_of_polynomial A T s r 1 (CompactOne.D A T s r)
    (CompactOne.numerator A T s r) (CompactOne.normalized_eq A T s r hu)
    (CompactOne.polynomial_commutation A T s r) i j

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem words1 (A T s r : K) (hu : unitOpen A T s r 1) (j : Fin 3) :
    denom A T s r 1 • extraWord A T s r 1 j=
      ∑ i : Fin 3,relation A T s r 1 i j • baseWord A T s r 1 i := by
  exact words_of_polynomial A T s r 1 (CompactOne.D A T s r)
    (CompactOne.numerator A T s r) (CompactOne.D_ne_zero A T s r hu)
    (CompactOne.normalized_eq A T s r hu) (CompactOne.polynomial_words A T s r) j

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem trace1 (A T s r : K) (hu : unitOpen A T s r 1) :
    (normalized A T s r 1 0*grading).trace=0 := by
  exact trace_of_polynomial A T s r 1 (CompactOne.D A T s r)
    (CompactOne.numerator A T s r) (CompactOne.normalized_eq A T s r hu)
    (CompactOne.polynomial_trace A T s r)

end Brent.Paper2.Spectral.CanonicalTargets
