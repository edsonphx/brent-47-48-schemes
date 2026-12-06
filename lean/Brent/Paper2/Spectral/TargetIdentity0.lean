import Brent.Paper2.Spectral.CompactTargetZeroNormalization
import Brent.Paper2.Spectral.CompactTargetZeroIdentities

namespace Brent.Paper2.Spectral.CanonicalTargets
open scoped BigOperators
open Nonlinear.PhysicalSource (Hpoly H0 H1 flip)
variable {K : Type*} [Field K] [CharZero K]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem commutation0 (A T s r : K) (hu : unitOpen A T s r 0)
    (i j : Fin 3) :
    Commute (normalized A T s r 0 i) (normalized A T s r 0 j) := by
  exact commutation_of_polynomial A T s r 0 (CompactZero.D A T s r)
    (CompactZero.numerator A T s r) (CompactZero.normalized_eq A T s r hu)
    (CompactZero.numerator_commute A T s r) i j

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem words0 (A T s r : K) (hu : unitOpen A T s r 0) (j : Fin 3) :
    denom A T s r 0 • extraWord A T s r 0 j=
      ∑ i : Fin 3,relation A T s r 0 i j • baseWord A T s r 0 i := by
  exact words_of_polynomial A T s r 0 (CompactZero.D A T s r)
    (CompactZero.numerator A T s r) (CompactZero.D_ne_zero A T s r hu)
    (CompactZero.normalized_eq A T s r hu) (CompactZero.numerator_words A T s r) j

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem trace0 (A T s r : K) (hu : unitOpen A T s r 0) :
    (normalized A T s r 0 0*grading).trace=0 := by
  exact trace_of_polynomial A T s r 0 (CompactZero.D A T s r)
    (CompactZero.numerator A T s r) (CompactZero.normalized_eq A T s r hu)
    (CompactZero.numerator_trace A T s r)

end Brent.Paper2.Spectral.CanonicalTargets
