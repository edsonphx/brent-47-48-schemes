import Brent.Paper2.Nonlinear.GraphParityInvolution
import Brent.Paper2.GraphScalarCoordinates

/-! The original graph numerator and denominator transform by the
same nonzero scalar.  Consequently the dependent graph coordinate
`cgraph` is unchanged by the exact graph parity involution. -/
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Brent.Paper2.Nonlinear.Receiving
variable {F : Type*} [Field F] [CharZero F] [DecidableEq F]

def graphParityScale (b : GraphBase F) : F :=
  (b.A - b.T)^4 / ((b.A + b.T)^4 * (b.z + 1)^3)

theorem graphParityScale_nonzero (b : GraphBase F)
    (hp : b.A + b.T ≠ 0) (hm : b.A - b.T ≠ 0) (hz : b.z + 1 ≠ 0) :
    graphParityScale b ≠ 0 :=
  div_ne_zero (pow_ne_zero 4 hm) (mul_ne_zero (pow_ne_zero 4 hp) (pow_ne_zero 3 hz))

theorem graphParity_g0 (b : GraphBase F)
    (hp : b.A + b.T ≠ 0) (hz : b.z + 1 ≠ 0) :
    ActualGraph.g0 (graphParityInvolution b).A (graphParityInvolution b).T
        (graphParityInvolution b).z (graphParityInvolution b).y =
      graphParityScale b * ActualGraph.g0 b.A b.T b.z b.y := by
  have hq : ActualGraph.q b.A (-b.T) = (b.A-b.T)^2 := by
    simp only [ActualGraph.q, sub_eq_add_neg]
  have hk : ActualGraph.κbase b.A (-b.T) = ActualGraph.κbase b.A b.T := by
    simp [ActualGraph.κbase]
  have hz2 : -b.z/(b.z+1)+2 = (b.z+2)/(b.z+1) :=
    PhysicalSource.parityInvolution_z2 b.physical hz
  simp only [graphParityInvolution, ActualGraph.g0, hq, hk, hz2,
    graphParityScale, ActualGraph.q, ← sub_eq_add_neg]
  generalize b.A+b.T = qp at hp ⊢
  generalize b.A-b.T = qm
  generalize b.z+1 = zz at hz ⊢
  field_simp [hp, hz] <;> ring

theorem graphParity_g1 (b : GraphBase F)
    (hp : b.A + b.T ≠ 0) (hz : b.z + 1 ≠ 0) :
    ActualGraph.g1 (graphParityInvolution b).A (graphParityInvolution b).T
        (graphParityInvolution b).z (graphParityInvolution b).y =
      graphParityScale b * ActualGraph.g1 b.A b.T b.z b.y := by
  have hq : ActualGraph.q b.A (-b.T) = (b.A-b.T)^2 := by
    simp only [ActualGraph.q, sub_eq_add_neg]
  have hk : ActualGraph.κbase b.A (-b.T) = ActualGraph.κbase b.A b.T := by
    simp [ActualGraph.κbase]
  have hz2 : -b.z/(b.z+1)+2 = (b.z+2)/(b.z+1) :=
    PhysicalSource.parityInvolution_z2 b.physical hz
  have hf : ActualGraph.pencil (-b.T) (-b.z/(b.z+1)) =
      -ActualGraph.pencil b.T b.z/(b.z+1)^2 :=
    PhysicalSource.parityInvolution_f b.physical hz
  simp only [graphParityInvolution, ActualGraph.g1, hq, hk, hz2, hf,
    graphParityScale, ActualGraph.q, ← sub_eq_add_neg]
  generalize b.A+b.T = qp at hp ⊢
  generalize b.A-b.T = qm
  generalize b.z+1 = zz at hz ⊢
  field_simp [hp, hz] <;> ring

/-- The selected dependent graph coordinate is invariant, including
the field's totalized division convention when its numerator vanishes. -/
theorem graphParity_cgraph (b : GraphBase F)
    (hp : b.A + b.T ≠ 0) (hm : b.A - b.T ≠ 0) (hz : b.z + 1 ≠ 0) :
    ActualGraph.cgraph (graphParityInvolution b).A (graphParityInvolution b).T
        (graphParityInvolution b).z (graphParityInvolution b).y =
      ActualGraph.cgraph b.A b.T b.z b.y := by
  unfold ActualGraph.cgraph
  rw [graphParity_g0 b hp hz, graphParity_g1 b hp hz, ← mul_neg]
  exact mul_div_mul_left _ _ (graphParityScale_nonzero b hp hm hz)

theorem graphParity_g1_nonzero (b : GraphBase F)
    (hp : b.A + b.T ≠ 0) (hm : b.A - b.T ≠ 0) (hz : b.z + 1 ≠ 0)
    (hg : ActualGraph.g1 b.A b.T b.z b.y ≠ 0) :
    ActualGraph.g1 (graphParityInvolution b).A (graphParityInvolution b).T
      (graphParityInvolution b).z (graphParityInvolution b).y ≠ 0 := by
  rw [graphParity_g1 b hp hz]
  exact mul_ne_zero (graphParityScale_nonzero b hp hm hz) hg

end Brent.Paper2.Nonlinear.Receiving
