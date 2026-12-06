import Brent.Paper2.Spectral.TargetIdentity0
import Brent.Paper2.Spectral.TargetIdentity1
import Brent.Paper2.Spectral.TargetIdentity2
import Brent.Paper2.Spectral.TargetIdentity3
import Brent.Paper2.Spectral.TargetIdentity4

namespace Brent.Paper2.Spectral.CanonicalTargets
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]

theorem commutation (A T s r : K) (g : Fin 5) (hu : unitOpen A T s r g)
    (i j : Fin 3) :
    Commute (normalized A T s r g i) (normalized A T s r g j) := by
  fin_cases g
  · exact commutation0 A T s r hu i j
  · exact commutation1 A T s r hu i j
  · exact commutation2 A T s r hu i j
  · exact commutation3 A T s r hu i j
  · exact commutation4 A T s r hu i j

theorem words (A T s r : K) (g : Fin 5) (hu : unitOpen A T s r g) (j : Fin 3) :
    denom A T s r g • extraWord A T s r g j=
      ∑ i : Fin 3,relation A T s r g i j • baseWord A T s r g i := by
  fin_cases g
  · exact words0 A T s r hu j
  · exact words1 A T s r hu j
  · exact words2 A T s r hu j
  · exact words3 A T s r hu j
  · exact words4 A T s r hu j

theorem trace (A T s r : K) (g : Fin 5) (hu : unitOpen A T s r g) :
    (normalized A T s r g 0*grading).trace=0 := by
  fin_cases g
  · exact trace0 A T s r hu
  · exact trace1 A T s r hu
  · exact trace2 A T s r hu
  · exact trace3 A T s r hu
  · exact trace4 A T s r hu

theorem word_span (A T s r : K) (g : Fin 5) (hu : unitOpen A T s r g)
    (hd : denom A T s r g≠0) (j : Fin 3) :
    extraWord A T s r g j=
      ∑ i : Fin 3,(relation A T s r g i j/denom A T s r g) • baseWord A T s r g i := by
  have h := congrArg (fun m : M (K:=K) => (denom A T s r g)⁻¹ • m) (words A T s r g hu j)
  simpa [smul_smul,Finset.smul_sum,inv_mul_cancel₀ hd,div_eq_mul_inv,mul_comm] using h

end Brent.Paper2.Spectral.CanonicalTargets
