import Brent.Paper2.Spectral.CanonicalTarget4Products
import Brent.Paper2.Spectral.CanonicalTarget4Algebra

namespace Brent.Paper2.Spectral.CanonicalTargets
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]

theorem commutation4 (A T s r : K) (hu : unitOpen A T s r 4)
    (i j : Fin 3) :
    Commute (normalized A T s r 4 i) (normalized A T s r 4 j) := by
  exact commutation_of_polynomial A T s r 4 (Compact4.D A T s r)
    (Compact4.numerator A T s r) (Compact4.normalized_eq A T s r hu)
    (Compact4.commutation_polynomial A T s r) i j

theorem words4 (A T s r : K) (hu : unitOpen A T s r 4) (j : Fin 3) :
    denom A T s r 4 • extraWord A T s r 4 j=
      ∑ i : Fin 3,relation A T s r 4 i j • baseWord A T s r 4 i := by
  exact words_of_polynomial A T s r 4 (Compact4.D A T s r)
    (Compact4.numerator A T s r) (Compact4.D_ne_zero A T s r hu)
    (Compact4.normalized_eq A T s r hu) (Compact4.words_polynomial A T s r) j

theorem trace4 (A T s r : K) (hu : unitOpen A T s r 4) :
    (normalized A T s r 4 0*grading).trace=0 := by
  exact trace_of_polynomial A T s r 4 (Compact4.D A T s r)
    (Compact4.numerator A T s r) (Compact4.normalized_eq A T s r hu)
    (Compact4.trace_polynomial A T s r)

end Brent.Paper2.Spectral.CanonicalTargets
