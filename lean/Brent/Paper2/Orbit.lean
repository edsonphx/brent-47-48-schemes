import Brent.Paper2.Orbit.Rank
import Brent.Paper2.Orbit.Families
import Brent.Paper2.BinaryLift

namespace Brent.Paper2.Orbit
open Brent.PackedRank

open Brent.Paper2.GermFamily

theorem binary_localDimension_ge_139 (p : BinaryPoint) :
    139 ≤ ringKrullDim (BinaryLocalRing p) := by
  obtain ⟨dir,hdir⟩ := Census.Minors.exists_independent_subfamily
    (coefficient (binary p)) (n := 139) (by rw [orbit_rank])
  exact lower_of_directions (binary p) dir (binary_solves p) hdir

theorem binary_localDimension_eq_139 (p : BinaryPoint) :
    ringKrullDim (BinaryLocalRing p) = 139 :=
  le_antisymm (binary_localDimension_le_139 p) (binary_localDimension_ge_139 p)

end Brent.Paper2.Orbit
