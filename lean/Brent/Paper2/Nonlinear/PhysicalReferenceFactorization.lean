import Brent.Paper2.Nonlinear.RootFreeEven
import Brent.Paper2.Nonlinear.PhysicalReferenceMap
import Brent.Paper2.Nonlinear.PhysicalPairingAssembly
import Brent.Paper2.Nonlinear.Pairing0
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The original weighted-reference factorization. These three proofs
are shared with the full source resolvent without importing its later
receiving formulas. All physical matrices keep their original definitions. -/
namespace Brent.Paper2.Nonlinear.PhysicalReference
open PhysicalSource Receiving
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem omega_skew (b : PhysicalSource.Base K) :
    (Om b).transpose = -Om b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Om,graded,omega,Matrix.transpose_apply,Matrix.neg_apply,Fin.ofNat] <;> ring

theorem transpose_pairing (b : PhysicalSource.Base K) (u : UnitOpen b) :
    (R b 0).transpose * Om b * D b 1 =
      (R b 1).transpose * Om b * D b 0 := by
  have hp := full_pairing_of_blocks b 0 (pairing0 b u) (pairing0 (flip b) u.flip)
  ext i j
  have h := congrArg (fun M : M8 => M i j) (congrArg Matrix.transpose hp).symm
  simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,omega_skew,
    Matrix.mul_neg,Matrix.neg_mul,Matrix.neg_apply,neg_inj,mul_assoc] using h

theorem reference_linear (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det ≠ 0) (x : K) :
    (refR b x).transpose * Om b.physical =
      ((R b.physical 1).transpose * Om b.physical) * shift (X b) x := by
  let O := Om b.physical
  let A := (R b.physical 1).transpose * O
  have h := congrArg (fun M : M8 => M * inv (D b.physical 1))
    (transpose_pairing b.physical u)
  simp only [mul_assoc,inv_right _ hd,mul_one] at h
  have h0 : (R b.physical 0).transpose * O = A * X b := by
    simpa only [A,O,X,cache_eq,mul_assoc] using h
  rw [refR,cache_eq,Matrix.transpose_add,Matrix.transpose_smul,
    Matrix.add_mul,Matrix.smul_mul,h0,shift,Matrix.mul_add,
    Matrix.mul_smul,mul_one]

end Brent.Paper2.Nonlinear.PhysicalReference
