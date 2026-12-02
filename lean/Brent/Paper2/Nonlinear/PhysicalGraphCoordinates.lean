import Brent.Paper2.Nonlinear.PhysicalSource

/-! The original graph-to-physical coordinate formula. -/
namespace Brent.Paper2.Nonlinear.OriginalTotal
open PhysicalSource
variable {K : Type*} [Field K]

/-- Correct graph base conversion: y is the original graph
coordinate; w is the coefficient variable used by PhysicalSource. -/
def physicalBase (A T s r z y : K) : Base K :=
  ⟨A,T,s,r,z,4*A*T*y/(A+T)^2-z⟩

end Brent.Paper2.Nonlinear.OriginalTotal
