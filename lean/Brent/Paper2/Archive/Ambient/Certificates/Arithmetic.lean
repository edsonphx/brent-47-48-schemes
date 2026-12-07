import Brent.Paper2.Archive.Ambient.Polynomial
import Brent.Paper2.Archive.SparseExpression
import Brent.Paper2.Archive.KernelReflexivity
import Mathlib.Tactic.FinCases

/-! Additive, exact-list arithmetic for the ambient certificates.
The comparison key is cached, never used as a substitute for exponent equality.
The equality lemmas preserve even the original stable order on colliding keys.
No semantic-completeness claim about `eqCheck` is needed. -/
namespace Brent.Paper2.Archive.AmbientChart.Certificates
open SparseRat SparsePullback
open scoped AmbientChart

set_option Elab.async false

def normalEq (p : S) : S := SparseExpression.normalize p

theorem normalEq_eq (p : S) : normalEq p = normal p :=
  SparseExpression.normalize_eq p

/-- Empty left factors return before inspecting the right factor. -/
def mulEq : S → S → S
  | [], _ => []
  | _, [] => []
  | a, b => normalEq (mul a b)

theorem mulEq_eq (a b : S) : mulEq a b = a * b := by
  change mulEq a b = mulN a b
  cases a with
  | nil => rfl
  | cons x xs =>
    cases b with
    | nil =>
      have hz : mul (x :: xs) ([] : S) = [] := by
        have h (p : S) : mul p ([] : S) = [] := by
          induction p with
          | nil => rfl
          | cons t ts ih =>
            change [] ++ mul ts [] = []
            exact ih
        exact h _
      change [] = normal (mul (x :: xs) [])
      rw [hz]
      rfl
    | cons y ys => exact normalEq_eq _

def subEq (a b : S) : S := normalEq (a ++ neg b)

theorem subEq_eq (a b : S) : subEq a b = a - b :=
  normalEq_eq _

def eqCheckEq (a b : S) : Bool := (normalEq (subEq a b)).isEmpty

theorem eqCheckEq_eq (a b : S) : eqCheckEq a b = eqCheck a b := by
  simp only [eqCheckEq, normalEq_eq, subEq_eq]
  rfl

/-- A closed witness for the optimized computation proves the original
Boolean result by exact equality, without a semantic converse. -/
theorem eqCheck_of_certificate (a b : S) (h : eqCheckEq a b = true) :
    eqCheck a b = true := by
  rw [← eqCheckEq_eq]
  exact h

end Brent.Paper2.Archive.AmbientChart.Certificates
