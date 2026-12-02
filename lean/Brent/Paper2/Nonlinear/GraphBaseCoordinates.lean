import Brent.Paper2.Nonlinear.PhysicalGraphCoordinates

/-! The original six graph coordinates and their physical image. -/
namespace Brent.Paper2.Nonlinear.Receiving

structure GraphBase (K : Type*) where
  A : K
  T : K
  s : K
  r : K
  z : K
  y : K

variable {K : Type*} [Field K]
def GraphBase.physical (b : GraphBase K) : PhysicalSource.Base K :=
  OriginalTotal.physicalBase b.A b.T b.s b.r b.z b.y

end Brent.Paper2.Nonlinear.Receiving
