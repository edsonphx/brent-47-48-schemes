import Brent.Paper2.Nonlinear.GraphReflectionPolynomials
import Mathlib.Tactic.Ring

/-! Exact determinant formulas for the original even and odd graph frames.
The calculation uses the trace and determinant of the two original graph
numerators before expanding the four physical coordinates. -/
namespace Brent.Paper2.Nonlinear.Receiving
open PhysicalSource GraphReflection
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

namespace ParityBoundaryCoefficients

theorem ON_trace (p : Base K) : tr (ON p) = hn p := by
  simp [hn, tr, BN, ON]
  ring

theorem ON_det (p : Base K) : det (ON p) = dn p * (p.z + 1)^2 := by
  simp [dn, det, BN, ON, PhysicalSource.L]
  ring

end ParityBoundaryCoefficients

namespace SourceTangentAtZero

theorem dn_physical (b : Base K) :
    dn b = -4*b.A*b.T*b.w*(b.w+b.z)*G b := by
  simp [dn, det, BN, PhysicalSource.L, G, G0, k]
  ring

end SourceTangentAtZero

namespace GraphReflection

private theorem det_affine (a b : K) (M : M2 (K:=K)) :
    det (a • (1 : M2)+b • M)=a^2+a*b*tr M+b^2*det M := by
  simp [det,tr,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
  ring

private theorem det_affine_sub (a b : K) (M : M2 (K:=K)) :
    det (a • (1 : M2)-b • M)=a^2-a*b*tr M+b^2*det M := by
  simp [det,tr,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
  ring

/-- The even graph numerator has precisely the original reflection factor. -/
theorem even_frame_determinant (p : Base K) :
    det (VN p)=dn p*p.z^2*F p := by
  unfold VN
  rw [det_affine]
  change (F p-2*dn p*(p.z+1)*(p.z+2))^2+
    (F p-2*dn p*(p.z+1)*(p.z+2))*(hn p*p.z*(p.z+2))*hn p+
    (hn p*p.z*(p.z+2))^2*dn p=dn p*p.z^2*F p
  unfold F
  ring

/-- The odd graph numerator has the same physical determinant factor. -/
theorem odd_frame_determinant (p : Base K) :
    det (NN p)= -dn p*p.z^2*lvN p*(p.z+1)^2 := by
  unfold NN
  rw [det_affine_sub,ParityBoundaryCoefficients.ON_trace,
    ParityBoundaryCoefficients.ON_det]
  unfold lvN F
  ring

end GraphReflection
end Brent.Paper2.Nonlinear.Receiving
