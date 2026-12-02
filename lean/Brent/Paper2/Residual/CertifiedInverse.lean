import Brent.Paper2.Residual.InverseReplay
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! A total executable inverse with a proved mathematical specification.
Gaussian elimination is merely the fast path: the left-inverse check
is mandatory. If the check fails, the ordinary adjugate formula is
used. Thus generic rational identities need not assume correctness of
the untrusted elimination procedure. No native compiler is required. -/
namespace Brent.Paper2.Residual.InverseReplay
open scoped BigOperators
variable {K : Type*} [Field K] [DecidableEq K] {n : Nat}
abbrev M := Matrix (Fin n) (Fin n) K

def cachedInverse (A : M (K:=K) (n:=n)) : M (K:=K) (n:=n) :=
  let a := inverseArray A
  fun i j => (a.getD i.val #[]).getD j.val 0

theorem cachedInverse_eq (A : M (K:=K) (n:=n)) :
    cachedInverse A = inverse A := rfl

def adjInverse (A : M (K:=K) (n:=n)) : M (K:=K) (n:=n) :=
  A.det⁻¹ • A.adjugate

theorem adjInverse_left (A : M (K:=K) (n:=n)) (h : A.det ≠ 0) :
    adjInverse A * A = 1 := by
  rw [adjInverse, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul,
    inv_mul_cancel₀ h, one_smul]

theorem adjInverse_right (A : M (K:=K) (n:=n)) (h : A.det ≠ 0) :
    A * adjInverse A = 1 := by
  rw [adjInverse, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul,
    inv_mul_cancel₀ h, one_smul]

def certified (A : M (K:=K) (n:=n)) : M (K:=K) (n:=n) :=
  let B := cachedInverse A
  if ∀ i j : Fin n, (B*A) i j = (1 : M (K:=K) (n:=n)) i j
  then B else adjInverse A

theorem certified_left (A : M (K:=K) (n:=n)) (h : A.det ≠ 0) :
    certified A * A = 1 := by
  change (if ∀ i j : Fin n, (cachedInverse A * A) i j =
      (1 : M (K:=K) (n:=n)) i j
    then cachedInverse A else adjInverse A) * A = 1
  split
  · exact Matrix.ext (by assumption)
  · exact adjInverse_left A h

theorem certified_right (A : M (K:=K) (n:=n)) (h : A.det ≠ 0) :
    A * certified A = 1 := by
  exact Matrix.mul_eq_one_comm.mp (certified_left A h)

theorem certified_eq_nonsing (A : M (K:=K) (n:=n)) (h : A.det ≠ 0) :
    certified A = A⁻¹ :=
  (Matrix.inv_eq_left_inv (certified_left A h)).symm

theorem certified_of_left (A B : M (K:=K) (n:=n)) (h : B*A=1) :
    certified A = B := by
  have hd : A.det ≠ 0 := by
    intro hz
    have hh := congrArg Matrix.det h
    rw [Matrix.det_mul,hz,mul_zero,Matrix.det_one] at hh
    exact zero_ne_one hh
  rw [certified_eq_nonsing A hd,Matrix.inv_eq_left_inv h]

theorem certified_of_right (A B : M (K:=K) (n:=n)) (h : A*B=1) :
    certified A = B :=
  certified_of_left A B (Matrix.mul_eq_one_comm.mp h)

/-- The checked inverse commutes with scalar extension.  The target
algorithm may choose a different fast path; uniqueness of a left inverse
identifies its result with the image of the source inverse. -/
theorem map_certified {L : Type*} [Field L] [DecidableEq L]
    (f : K →+* L) (A : M (K:=K) (n:=n)) (h : A.det ≠ 0) :
    (certified A).map f = certified (A.map f) := by
  apply Eq.symm
  apply certified_of_left
  have hi := congrArg (fun B : M (K:=K) (n:=n) => B.map f)
    (certified_left A h)
  simpa only [Matrix.map_mul, Matrix.map_one f (map_zero f) (map_one f)] using hi

end Brent.Paper2.Residual.InverseReplay
