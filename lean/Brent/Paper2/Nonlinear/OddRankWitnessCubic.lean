import Brent.Paper2.Nonlinear.OddRulingOperator
import Brent.Paper2.Nonlinear.OddRulingCubicCertificate

/-! The original odd rank-witness sample and boundary conditions,
checked independently of the cross characteristic-quartic certificates.
Every declaration retains its original qualified mathematical name. -/
namespace Brent.Paper2.Nonlinear.RankWitnessCubic
open scoped BigOperators

namespace Odd
open OddRuling
local instance : Fact (Nat.Prime 1013) := ⟨by norm_num⟩

def cubic (c d : F) : F :=
  let M := rightRef.r+d • rightRef.u-(leftRef.r+c • leftRef.u)
  SmallDet.det4 (block M 0)-SmallDet.det4 (block M 1)

def valid (c d : F) : Prop :=
  cubic c d=0 ∧
    1+leftRef.s*c+leftRef.b*c*c≠0 ∧
    1+rightRef.s*d+rightRef.b*d*d≠0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem all_points : ∀ i : Fin 12, valid (points i).1 (points i).2 :=
  OddRulingCubicCertificate.original_points

theorem boundary_points : ∀ i : Fin 2,
    valid (boundaryPoints i).1 (boundaryPoints i).2 ∧
      1+OddRuling.el*(boundaryPoints i).1+OddRuling.em*(boundaryPoints i).2=0 :=
  OddRulingCubicCertificate.original_boundary_points

end Odd

end Brent.Paper2.Nonlinear.RankWitnessCubic
