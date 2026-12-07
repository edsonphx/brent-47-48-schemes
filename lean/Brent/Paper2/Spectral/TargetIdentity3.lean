import Brent.Paper2.Spectral.CanonicalTarget3Products
import Brent.Paper2.Spectral.CanonicalTarget3Commutation
import Brent.Paper2.Spectral.CanonicalTarget3Words

namespace Brent.Paper2.Spectral.CanonicalTargets
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]

theorem commutation3 (A T s r : K) (hu : unitOpen A T s r 3)
    (i j : Fin 3) :
    Commute (normalized A T s r 3 i) (normalized A T s r 3 j) :=
  commutation_of_polynomial A T s r 3 (Compact3.D A T s r)
    (Compact3.numerator A T s r) (Compact3.normalized_eq A T s r hu)
    (Compact3.numerator_commute A T s r) i j

theorem words3 (A T s r : K) (hu : unitOpen A T s r 3) (j : Fin 3) :
    denom A T s r 3 • extraWord A T s r 3 j=
      ∑ i : Fin 3,relation A T s r 3 i j • baseWord A T s r 3 i :=
  words_of_polynomial A T s r 3 (Compact3.D A T s r)
    (Compact3.numerator A T s r) (Compact3.D_ne_zero A T s r hu)
    (Compact3.normalized_eq A T s r hu) (Compact3.numerator_words A T s r) j

theorem trace3 (A T s r : K) (hu : unitOpen A T s r 3) :
    (normalized A T s r 3 0*grading).trace=0 :=
  trace_of_polynomial A T s r 3 (Compact3.D A T s r)
    (Compact3.numerator A T s r) (Compact3.normalized_eq A T s r hu)
    (Compact3.numerator_trace A T s r)

end Brent.Paper2.Spectral.CanonicalTargets
