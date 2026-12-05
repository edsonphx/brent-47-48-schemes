import Brent.Paper2.BinaryScheme.BinaryGeometry
import Brent.Paper2.Orbit.Linear

/-! The numbered orbit generators span the *entire* binary tangent
kernel, and the differential of the 142-dimensional connected group
parameter space has nullity three. The same declarations apply over
every field extension, without new numerical elimination. -/
namespace Brent.Paper2.BinaryScheme
open Brent.Paper2.Orbit
open scoped BigOperators



variable {K : Type*} [Field K] (f : ZMod 2 →+* K)

theorem binaryOver_tangent_rank (p : BinaryPoint) :
    Module.finrank K (LinearMap.ker (differential (binaryOver f p))) = 139 := by
  exact nullity_of_rank _ (binaryOver_jacobian_rank f p)

theorem binaryOver_tangent_eq_orbit (p : BinaryPoint) :
    LinearMap.range (orbitDifferential (binaryOver f p)) =
      LinearMap.ker (differential (binaryOver f p)) := by
  apply Submodule.eq_of_le_of_finrank_le
    (orbit_range_le_tangent _ (binaryOver_solves f p))
  rw [orbitDifferential_range,binaryOver_orbit_rank f p,binaryOver_tangent_rank f p]

theorem binaryOver_orbit_kernel_dimension (p : BinaryPoint) :
    Module.finrank K (LinearMap.ker (orbitDifferential (binaryOver f p))) = 3 := by
  have h := (orbitDifferential (binaryOver f p)).finrank_range_add_finrank_ker
  rw [orbitDifferential_range,binaryOver_orbit_rank f p,
    Module.finrank_fintype_fun_eq_card] at h
  change 139 + _ = 142 at h
  omega

/-- Every infinitesimal solution direction is an actual connected-action
direction; this is the form needed in a ramified normalization induction. -/
theorem binaryOver_tangent_lifts (p : BinaryPoint) (v : Variable Vertex Term47 → K)
    (hv : differential (binaryOver f p) v = 0) :
    ∃ a : Generator 47 → K, orbitDifferential (binaryOver f p) a = v := by
  have hm : v ∈ LinearMap.ker (differential (binaryOver f p)) :=
    LinearMap.mem_ker.mpr hv
  rw [← binaryOver_tangent_eq_orbit f p] at hm
  exact hm

end Brent.Paper2.BinaryScheme
