import Brent.Paper2.Archive.Ambient.Certificates.Arithmetic
import Brent.Paper2.Archive.Ambient.Certificates.Canonical

/-! Structural Boolean certificates for a pivot row of any of the three
ambient embeddings. The denominator is a monomial, and the residual's
adjacent-key condition supplies the exact checker-completeness premise. -/
namespace Brent.Paper2.Archive.AmbientChart.Certificates
open SparseRat SparsePullback
open scoped AmbientChart

/-- Exact list identity for a single selected summand. No polynomial
normalization or residual evaluation is required. -/
theorem sumFin_delta8 (a : Fin 8) (p : S) :
    sumFin (fun b : Fin 8 => if a = b then p else []) = p := by
  fin_cases a <;> simp [sumFin, sums, List.ofFn_succ]

/-- A delta embedding row reduces its original Boolean identity to a
support condition on one residual. Multiplication and normalization of
that residual are justified generically, not executed in a closed check. -/
theorem pivot_eqCheck (d : Term 6) (a : Fin 8) (r : Fin 8 → S) (e : Fin 8 → S)
    (he : ∀ b, e b = if a = b then [d] else [])
    (hc : Canonical.CollisionFree (r a)) :
    eqCheckEq (mulEq [d] (r a))
      (normalEq (sumFin fun b : Fin 8 => mulEq (e b) (r b))) = true := by
  have hs : (sumFin fun b : Fin 8 => mulEq (e b) (r b)) = mulEq [d] (r a) := by
    calc
      _ = sumFin (fun b : Fin 8 => if a = b then mulEq [d] (r a) else []) := by
        apply congrArg (fun f : Fin 8 → S => sumFin f)
        funext b
        rw [he b]
        by_cases hab : a = b
        · subst b
          simp only [if_pos rfl]
        · simp only [if_neg hab] <;> rfl
      _ = _ := sumFin_delta8 a _
  rw [hs, normalEq_eq, eqCheckEq_eq]
  apply Canonical.eqCheck_normal_right
  rw [mulEq_eq]
  change Canonical.CollisionFree (normal (mul [d] (r a)))
  exact Canonical.collisionFree_normal _ (Canonical.collisionFree_mul_singleton d (r a) hc)

end Brent.Paper2.Archive.AmbientChart.Certificates
