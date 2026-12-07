import Brent.CoordinateRing
import Brent.Paper2.Data.Base

/-! The original centered coordinates in an ordered Brent local ring,
independent of parameter germs and their differential rank. -/
namespace Brent.Paper2.GermFamily
open MvPolynomial IsLocalRing

variable {k : Type} [Field k] {r : Nat}
variable (p : Decomposition k Vertex (Fin r)) (hp : p.Solves)

noncomputable def coord (x : Variable Vertex (Fin r)) : PointLocalRing p hp :=
  algebraMap _ (PointLocalRing p hp)
    (Ideal.Quotient.mk (brentIdeal k Vertex (Fin r)) (X x - C (p.coordinates x)))

theorem coord_mem (x : Variable Vertex (Fin r)) :
    coord p hp x ∈ maximalIdeal (PointLocalRing p hp) := by
  rw [coord,IsLocalization.AtPrime.to_map_mem_maximal_iff (PointLocalRing p hp) (pointIdeal p hp)]
  change pointEvaluation p hp _ = 0
  simp [pointEvaluation]

end Brent.Paper2.GermFamily
