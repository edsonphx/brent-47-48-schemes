import Brent.Paper2.Residual.GaussianEliminationMatrixStep
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Total correctness for the unchanged Gaussian inverse program. The original
ordered pivot search, divisions, row updates, failure branch, and final getter
remain the objects of these statements. -/
namespace Brent.Paper2.Residual.GaussianEliminationStages

variable {F : Type*} [Field F] [DecidableEq F]
private local instance : Inhabited F := ⟨0⟩

/-- Every bounded prefix of the original replay succeeds with its invariant. -/
theorem replay_range_invariant {n : Nat}
    (M : Matrix (Fin n) (Fin n) F) (hdet : M.det ≠ 0) :
    ∀ m ≤ n, ∃ a : Rows F,
      replay n (List.range m) (initialRows M) = some a ∧ EliminationInvariant M m a := by
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨initialRows M, rfl, EliminationInvariant.initial M hdet⟩
  | succ m ih =>
    intro hm
    obtain ⟨a, hreplay, ha⟩ := ih (Nat.le_of_succ_le hm)
    obtain ⟨b, hstep, hb⟩ := ha.step (Nat.lt_of_succ_le hm)
    refine ⟨b, ?_, hb⟩
    rw [List.range_succ, replay_append, hreplay]
    simpa only [Option.bind_some, replay_cons, hstep, replay_nil]

/-- Nonsingularity guarantees that the original inverse getter is a left inverse. -/
theorem inverse_mul_of_det_ne_zero {n : Nat}
    (M : Matrix (Fin n) (Fin n) F) (hdet : M.det ≠ 0) :
    InverseReplay.inverse M * M = (1 : Matrix (Fin n) (Fin n) F) := by
  obtain ⟨a, hreplay, ha⟩ := replay_range_invariant M hdet n (Nat.le_refl n)
  exact inverse_mul_of_replay_invariant M a ha hreplay

/-- An independently checked left inverse certifies the existing algorithm.
The witness is used only to prove nonsingularity; it never replaces the
original Gaussian program's result. -/
theorem inverse_mul_of_left_inverse {n : Nat}
    (M B : Matrix (Fin n) (Fin n) F) (hBM : B * M = 1) :
    InverseReplay.inverse M * M = (1 : Matrix (Fin n) (Fin n) F) :=
  inverse_mul_of_det_ne_zero M (Matrix.det_ne_zero_of_left_inverse hBM)

end Brent.Paper2.Residual.GaussianEliminationStages
