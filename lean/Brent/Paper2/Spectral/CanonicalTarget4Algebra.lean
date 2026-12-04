import Brent.Paper2.Spectral.CanonicalTarget4AlgebraCommutation
import Brent.Paper2.Spectral.CanonicalTarget4AlgebraWords

/-! Assembly of the separately compiled fourth-target polynomial certificates. -/
namespace Brent.Paper2.Spectral.CanonicalTargets.Compact4
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem trace_polynomial (A T s r : K) :
    (numerator A T s r 0 * grading).trace = 0 := by
  simp only [grading, Matrix.trace, Matrix.mul_diagonal, Fin.sum_univ_succ,
    Fin.sum_univ_zero, add_zero, zero_add]
  simp [numerator, K0]
  ring

end Brent.Paper2.Spectral.CanonicalTargets.Compact4
