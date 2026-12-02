import Brent.Paper2.Nonlinear.PhysicalGraphMatrices
import Brent.Paper2.Nonlinear.GraphParityMatrices

/-! The exact graph-matrix exchange in the original physical
coordinates. These identities connect the graph-coordinate parity
map with the unchanged physical matrix formulas. -/
namespace Brent.Paper2.Nonlinear.Receiving.GraphParityPhysicalMatrices
open PhysicalSource GraphReflection GraphParityMatrices
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem graphC_transform (p : Base K) (u : UnitOpen p) :
    graphC (parityInvolution p)=graphC p := by
  unfold graphC
  rw [parityInvolution_k, parityInvolution_wz,
    parityInvolution_z2 p u.z1, parityInvolution_G p u.z1]
  dsimp only [parityInvolution]
  field_simp [u.z1, u.z, u.G] <;> ring

theorem physicalY_transform (p : Base K) (u : UnitOpen p)
    (hm : p.A-p.T≠0) (htp : p.T+1≠0) :
    physicalY (parityInvolution p)=(p.z+1)⁻¹ • had p (physicalY p) := by
  simp only [physicalY, graphC_transform p u, parityInvolution_k]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [had, MarkedGraph.had, parityInvolution, Matrix.smul_apply, smul_eq_mul] <;>
    field_simp [u.A, u.T, u.A1, u.z1, hm, htp] <;> ring

theorem physicalY_odd_transform (p : Base K) (u : UnitOpen p)
    (hm : p.A-p.T≠0) (hp : p.A+p.T≠0)
    (htp : p.T+1≠0) (htm : p.T-1≠0) :
    had (parityInvolution p) (physicalY (parityInvolution p))=
      (p.z+1)⁻¹ • physicalY p := by
  rw [physicalY_transform p u hm htp]
  ext i j
  change ((p.z+1)⁻¹*(physicalY p i j*MarkedGraph.had p.A p.T i j))*
      MarkedGraph.had p.A (-p.T) i j = (p.z+1)⁻¹*physicalY p i j
  rw [mul_assoc, mul_assoc, had_inverse p.A p.T hm hp htp htm, mul_one]

end Brent.Paper2.Nonlinear.Receiving.GraphParityPhysicalMatrices
