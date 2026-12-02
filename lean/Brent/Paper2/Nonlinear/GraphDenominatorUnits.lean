import Brent.Paper2.Nonlinear.GraphBaseCoordinates
import Brent.Paper2.GraphScalarCoordinates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The graph denominator is a scaled original physical source factor.
Its nonvanishing therefore follows from the existing physical exclusions. -/
namespace Brent.Paper2.Nonlinear.Receiving.GraphDenominatorUnits
open PhysicalSource
variable {K : Type*} [Field K]

/-- The original physical exclusion of `w + z = 0` already excludes
`A + T = 0` in graph coordinates. This uses the original totalized
division formula and needs no cancellation assumption. -/
theorem coordinate_sum_nonzero (b : GraphBase K)
    (hwz : b.physical.w+b.physical.z≠0) : b.A+b.T≠0 := by
  intro hp
  apply hwz
  simp [GraphBase.physical,OriginalTotal.physicalBase,hp]

theorem denominator_identity (b : GraphBase K) (hA : b.A ≠ 0)
    (hp : b.A+b.T ≠ 0) :
    ActualGraph.g1 b.A b.T b.z b.y =
      -(b.A+b.T)^4*b.z*G b.physical/b.A := by
  simp only [ActualGraph.g1,ActualGraph.q,ActualGraph.κbase,ActualGraph.pencil,
    G,G0,k,GraphBase.physical,OriginalTotal.physicalBase]
  field_simp [hA,hp] <;> ring

/-- The original physical source factor already excludes the graph
denominator divisor, over any field. -/
theorem denominator_nonzero (b : GraphBase K) (hA : b.A ≠ 0)
    (hp : b.A+b.T ≠ 0) (hz : b.z ≠ 0) (hG : G b.physical ≠ 0) :
    ActualGraph.g1 b.A b.T b.z b.y ≠ 0 := by
  rw [denominator_identity b hA hp]
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 4 hp)) hz) hG) hA

end Brent.Paper2.Nonlinear.Receiving.GraphDenominatorUnits
