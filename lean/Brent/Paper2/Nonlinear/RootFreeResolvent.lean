import Brent.Paper2.Nonlinear.RootFreeEven
import Brent.Paper2.Nonlinear.MatrixQuadraticResolvent

/-! Exact scalar remainder of the original root-free receiving resolvent.
The formula holds before choosing a donor root or imposing source
pairing identities. At the selected donor root the remainder vanishes. -/
namespace Brent.Paper2.Nonlinear.Receiving

open PhysicalSource
variable {K : Type*} [Field K] [DecidableEq K]

theorem resolvent_remainder (b : GraphBase K) (x : K)
    (hd : (D b.physical 1).det ≠ 0)
    (hs : (shift (X b) x).det ≠ 0) :
    resolvent b x = D b.physical 0 - (cg b.physical + x) • D b.physical 1 +
      (x * x + cg b.physical * x - b.A) •
        (inv (shift (X b) x) * D b.physical 1) := by
  have h : Q b * inv (shift (X b) x) =
      X b - (cg b.physical + x) • (1 : M8 (K := K)) +
        (x * x + cg b.physical * x - b.A) • inv (shift (X b) x) := by
    simpa only [Q, cache_eq] using
      MatrixQuadraticResolvent.remainder_mul_right_inverse
        (X b) (inv (shift (X b) x)) b.A (cg b.physical) x (inv_right _ hs)
  rw [resolvent, h, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.one_mul, donor_zero b hd]

/-- Specialization at the original donor quadratic cancels the full
shifted inverse, leaving only the two original physical donor slices. -/
theorem resolvent_at_donor_root (b : GraphBase K) (x : K)
    (hx : x * x + cg b.physical * x - b.A = 0)
    (hd : (D b.physical 1).det ≠ 0)
    (hs : (shift (X b) x).det ≠ 0) :
    resolvent b x = D b.physical 0 - (cg b.physical + x) • D b.physical 1 := by
  rw [resolvent_remainder b x hd hs, hx, zero_smul, add_zero]

end Brent.Paper2.Nonlinear.Receiving
