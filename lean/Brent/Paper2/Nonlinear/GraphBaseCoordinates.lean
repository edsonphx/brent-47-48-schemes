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

@[simp] theorem GraphBase.physical_A (b : GraphBase K) : b.physical.A = b.A := rfl
@[simp] theorem GraphBase.physical_T (b : GraphBase K) : b.physical.T = b.T := rfl
@[simp] theorem GraphBase.physical_s (b : GraphBase K) : b.physical.s = b.s := rfl
@[simp] theorem GraphBase.physical_r (b : GraphBase K) : b.physical.r = b.r := rfl
@[simp] theorem GraphBase.physical_z (b : GraphBase K) : b.physical.z = b.z := rfl

end Brent.Paper2.Nonlinear.Receiving
