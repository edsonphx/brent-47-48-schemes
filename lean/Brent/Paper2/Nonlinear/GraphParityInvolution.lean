import Brent.Paper2.Nonlinear.GraphBaseCoordinates
import Brent.Paper2.Nonlinear.PhysicalParityInvolution

/-! The physical source parity involution in the original graph
coordinates.  Its physical image is proved from the original
`physicalBase` formula, so it introduces no independent source. -/
namespace Brent.Paper2.Nonlinear.Receiving
variable {F : Type*} [Field F] [CharZero F] [DecidableEq F]

def graphParityInvolution (b : GraphBase F) : GraphBase F :=
  { b with
    T := -b.T
    z := -b.z / (b.z + 1)
    y := b.y * (b.A - b.T)^2 / ((b.A + b.T)^2 * (b.z + 1)) }

theorem graphParityInvolution_z1 (b : GraphBase F) (hz : b.z + 1 ≠ 0) :
    (graphParityInvolution b).z + 1 = (b.z + 1)⁻¹ :=
  PhysicalSource.parityInvolution_z1 b.physical hz

/-- The transformed graph parameters give exactly the transformed
physical source, including its original dependent `w` coordinate. -/
theorem graphParityInvolution_physical (b : GraphBase F)
    (hp : b.A + b.T ≠ 0) (hm : b.A - b.T ≠ 0) (hz : b.z + 1 ≠ 0) :
    (graphParityInvolution b).physical = PhysicalSource.parityInvolution b.physical := by
  dsimp only [graphParityInvolution, GraphBase.physical,
    OriginalTotal.physicalBase, PhysicalSource.parityInvolution]
  congr 1
  simp only [← sub_eq_add_neg]
  field_simp [hp, hm, hz] <;> ring

theorem graphParityInvolution_twice (b : GraphBase F)
    (hp : b.A + b.T ≠ 0) (hm : b.A - b.T ≠ 0) (hz : b.z + 1 ≠ 0) :
    graphParityInvolution (graphParityInvolution b) = b := by
  rw [graphParityInvolution, graphParityInvolution_z1 b hz]
  cases b
  simp only [graphParityInvolution, neg_neg, sub_neg_eq_add, ← sub_eq_add_neg]
  congr 1 <;> field_simp [hp, hm, hz] <;> ring

theorem graphParityInvolution_physical_open (b : GraphBase F)
    (o : PhysicalSource.UnitOpen b.physical)
    (hp : b.A + b.T ≠ 0) (hm : b.A - b.T ≠ 0) :
    PhysicalSource.UnitOpen (graphParityInvolution b).physical := by
  rw [graphParityInvolution_physical b hp hm o.z1]
  exact o.parityInvolution

end Brent.Paper2.Nonlinear.Receiving
