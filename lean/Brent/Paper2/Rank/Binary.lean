import Brent.Paper2.Rank.InverseCertificates.AT47
import Brent.Paper2.Rank.InverseCertificates.KM47
import Brent.Paper2.Rank.InverseCertificates.C3
import Brent.Paper2.Rank.InverseCertificates.C4
import Brent.Paper2.Rank.InverseCertificates.C5
import Brent.Paper2.Rank.InverseCertificates.Gamma47B
import Brent.Paper2.Orbit.Rank
import Brent.Paper2.TensorSlices.Binary

/-! Exact Jacobian rank from a sparse right-inverse lower bound and the
independent 139-dimensional orbit inside the actual tangent kernel.
No numerical elimination, pivot, ordering or coverage trace is used. -/
namespace Brent.Paper2
open Brent.Paper2.Orbit Brent.Paper2.BinaryScheme

theorem binary_jacobian_rank_lower (p : BinaryPoint) :
    2117 ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range
      (fun x : Variable Vertex Term47 => fun e : EquationIndex Vertex =>
        (binary p).jacobianColumn x e.1 e.2.1 e.2.2))) := by
  apply rank_ge_of_sparse_trace (binaryInt p)
  cases p
  · exact Rank.InverseCertificates.AT47.rank_lower
  · exact Rank.InverseCertificates.KM47.rank_lower
  · exact Rank.InverseCertificates.C3.rank_lower
  · exact Rank.InverseCertificates.C4.rank_lower
  · exact Rank.InverseCertificates.C5.rank_lower
  · exact Rank.InverseCertificates.Gamma47B.rank_lower

theorem binary_jacobian_rank (p : BinaryPoint) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range
      (fun x : Variable Vertex Term47 => fun e : EquationIndex Vertex =>
        (binary p).jacobianColumn x e.1 e.2.1 e.2.2))) = 2117 := by
  have hl := binary_jacobian_rank_lower p
  have hk := Submodule.finrank_mono (orbit_range_le_tangent (binary p) (binary_solves p))
  rw [orbitDifferential_range,orbit_rank] at hk
  have hr := (differential (binary p)).finrank_range_add_finrank_ker
  unfold differential at hr
  rw [Matrix.range_mulVecLin,Module.finrank_pi,variable_count_47] at hr
  change Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range
    (fun x : Variable Vertex Term47 => fun e : EquationIndex Vertex =>
      (binary p).jacobianColumn x e.1 e.2.1 e.2.2))) +
    Module.finrank (ZMod 2) (LinearMap.ker (differential (binary p))) = 2256 at hr
  omega

theorem binary_tangent_dimension (p : BinaryPoint) :
    Module.finrank (ZMod 2) (LinearMap.ker (differential (binary p))) = 139 := by
  exact nullity_of_rank (binary p) (binary_jacobian_rank p)


end Brent.Paper2
