import Brent.Paper2.BinaryScheme.OrbitTangent
import Brent.Paper2.Orbit.CentralDirections

namespace Brent.Paper2.BinaryOrbit
open Brent.Paper2.BinaryScheme Brent.Paper2.Orbit
open scoped BigOperators

/-- The three explicit central directions span the whole binary orbit
differential kernel after any field extension. -/
theorem binary_central_kernel {K : Type*} [Field K] (f : ZMod 2 →+* K) (p : BinaryPoint) :
    Submodule.span K (Set.range (centralBasis (K := K))) =
      LinearMap.ker (orbitDifferential (binaryOver f p)) := by
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨h,rfl⟩
    exact LinearMap.mem_ker.mpr (centralBasis_zero (binaryOver f p) h)
  · rw [finrank_span_eq_card (centralBasis_independent (K := K)),
      Fintype.card_fin,binaryOver_orbit_kernel_dimension f p]

end Brent.Paper2.BinaryOrbit
