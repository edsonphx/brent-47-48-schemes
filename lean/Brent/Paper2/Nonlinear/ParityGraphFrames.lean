import Brent.Paper2.Nonlinear.ParityBoundaryCoefficients

/-! The original even and odd graph frames are exchanged by physical
parity. These polynomial identities transport the frame determinants
without introducing any new receiving commutation condition. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Brent.Paper2.Nonlinear.Receiving.ParityGraphFrames
open PhysicalSource GraphReflection ParityBoundaryCoefficients
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem adj_involutive (M : M2 (K := K)) : adj (adj M) = M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adj]

theorem adj_scaled (c : K) (M : M2 (K := K)) : adj (c • M) = c • adj M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adj, Matrix.smul_apply, smul_eq_mul]

/-- Exact numerator covariance of the original even graph frame. -/
theorem VN_transform (p : Base K) (hz : p.z+1 ≠ 0) :
    VN (parityInvolution p) = (-(p.z+1)^8)⁻¹ • adj (NN p) := by
  have ht : ON p 1 1 = hn p - ON p 0 0 := by
    have h := ON_trace p
    unfold tr at h
    linear_combination h
  unfold VN
  rw [F_transform p hz, dn_transform p hz, hn_transform p hz, BN_transform p hz]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [NN, adj, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.one_apply, smul_eq_mul, ht, lvN_reduced, F, parityInvolution]
  all_goals
    field_simp [hz] <;> ring

/-- Exact numerator covariance of the original odd graph frame. -/
theorem NN_transform (p : Base K) (hz : p.z+1 ≠ 0) :
    NN (parityInvolution p) = (-(p.z+1)^8)⁻¹ • adj (VN p) := by
  have hz' : (parityInvolution p).z+1 ≠ 0 := by
    rw [parityInvolution_z1 p hz]
    exact inv_ne_zero hz
  have h := VN_transform (parityInvolution p) hz'
  rw [parityInvolution_twice p hz, parityInvolution_z1 p hz] at h
  have ha := congrArg adj h
  rw [adj_scaled, adj_involutive] at ha
  have hm := congrArg (fun M : M2 (K := K) => (-(p.z+1)^8)⁻¹ • M) ha
  ext i j
  have he := congrFun (congrFun hm.symm i) j
  simpa [Matrix.smul_apply, smul_eq_mul, hz] using he

def evenValue (p : Base K) : M2 (K := K) := (F p)⁻¹ • VN p
def oddValue (p : Base K) : M2 (K := K) := (lvN p)⁻¹ • adj (NN p)

/-- The physical even frame at the involuted source is exactly the
original odd frame, with no additional matrix gauge. -/
theorem evenValue_transform (p : Base K) (hz : p.z+1 ≠ 0) (hl : lvN p ≠ 0) :
    evenValue (parityInvolution p) = oddValue p := by
  rw [evenValue, F_transform p hz, VN_transform p hz, smul_smul, oddValue]
  congr 1
  field_simp [hz, hl] <;> ring

theorem oddValue_transform (p : Base K) (hz : p.z+1 ≠ 0) (hF : F p ≠ 0) :
    oddValue (parityInvolution p) = evenValue p := by
  rw [oddValue, lvN_transform p hz, NN_transform p hz,
    adj_scaled, adj_involutive, smul_smul, evenValue]
  congr 1
  field_simp [hz, hF] <;> ring

end Brent.Paper2.Nonlinear.Receiving.ParityGraphFrames
