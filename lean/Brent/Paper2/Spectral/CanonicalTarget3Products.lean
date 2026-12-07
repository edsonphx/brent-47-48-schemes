import Brent.Paper2.Spectral.CanonicalTarget3Product0
import Brent.Paper2.Spectral.CanonicalTarget3Product1
import Brent.Paper2.Spectral.CanonicalTarget3Product2
import Brent.Paper2.Spectral.CanonicalTarget3Units
import Brent.Paper2.Spectral.CanonicalTargetNormalization

namespace Brent.Paper2.Spectral.CanonicalTargets.Compact3
variable {K : Type*} [Field K] [CharZero K]

theorem normalized_eq (A T s r : K) (hu : unitOpen A T s r 3) (h : Fin 3) :
    normalized A T s r 3 h = (D A T s r)⁻¹ • numerator A T s r h := by
  apply normalized_eq_of_scaled_product A T s r 3 h _ _ hu (D_ne_zero A T s r hu)
  fin_cases h
  · exact K0_product A T s r
  · exact K1_product A T s r
  · exact K2_product A T s r

end Brent.Paper2.Spectral.CanonicalTargets.Compact3
