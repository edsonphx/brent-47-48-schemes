import Brent.Paper2.Nonlinear.SourceTangentWeightedData

/-! Exact Pfaffian of the six-entry weighted source coordinates.
The archived eta denominator remains opaque, so no replacement
normalization or source specialization enters the certificate. -/
namespace Brent.Paper2.Nonlinear.Receiving.SourceTangentAtZero
open PhysicalSource GraphReflection DonorDivisionBoundary
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def weightedPfaffian (b : Base K) : K :=
  b.r*(EtaDivisionData.etaDen b)^2 /
    (1024*b.A*b.T*(b.A+1)*(b.s+b.r)*(b.s*b.r+1)*(xN b)^2)

theorem weighted_entries_pf (b : Base K) :
    SkewProduct.pf (weightedEntries b)=
      4*b.A*b.T*b.r*(b.s+b.r)*(b.s*b.r+1) := by
  simp [SkewProduct.pf,weightedEntries,k]
  ring

theorem weighted_seed_pf (b : Base K) :
    pf (weightedDiagonal b*SkewProduct.skew (weightedEntries b)*weightedDiagonal b)=
      4*b.A^3*b.T*(b.A+1)*(k b)^2*b.r*(b.s+b.r)*(b.s*b.r+1) := by
  have h :
      pf (weightedDiagonal b*SkewProduct.skew (weightedEntries b)*weightedDiagonal b)=
        (b.A^2*(k b)^2*(b.A+1))*SkewProduct.pf (weightedEntries b) := by
    simp [pf,weightedDiagonal,SkewProduct.skew,SkewProduct.pf,
      Matrix.diagonal_mul,Matrix.mul_diagonal]
    ring
  rw [h,weighted_entries_pf]
  ring

/-- The scalar Pfaffian certificate requires only the original source
open and the original graph slope denominator. Eta itself may vanish. -/
theorem sparse_weighted_pf (b : Base K) (u : UnitOpen b) (hx : xN b≠0) :
    pf (sparseWeighted b)=weightedPfaffian b := by
  have hk : k b≠0 := u.k
  have hs : pf (sparseWeighted b)=(weightedScalar b)^2*
      pf (weightedDiagonal b*SkewProduct.skew (weightedEntries b)*weightedDiagonal b) := by
    simp [sparseWeighted,pf,SkewProduct.pf,Matrix.smul_apply,smul_eq_mul]
    ring
  rw [hs,weighted_seed_pf]
  unfold weightedScalar weightedPfaffian
  field_simp [u.A,u.T,u.A1,hk,u.sr,u.sr1,hx]
  ring

end Brent.Paper2.Nonlinear.Receiving.SourceTangentAtZero
