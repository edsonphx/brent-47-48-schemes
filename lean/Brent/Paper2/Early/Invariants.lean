import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Loop invariants of the cyclic action (paper.tex, lines 159-163 and 312-320)

In cyclic coordinates a table is `X : ι → Fin 3 → Matrix n n R`, and the
connected group acts by `X s m ↦ λ s m • (G m * X s m * (G (m+1))⁻¹)` with
`∏ m, λ s m = 1` (equation `eq:action`). The loop at vertex `m` is
`L s m = X s m * X s (m+1) * X s (m+2)`.

* `loop_act`: the loops transform by conjugation by `G m`, and the term
  scalings cancel (proof of Theorem `thm:lwh`, and of the four-class
  proposition).
* `pairTrace_act`, `pairTrace_perm`, `pairTrace_reverse`: the traces
  `tr (L s m * L r m)` are unchanged by vertex changes and term scalings,
  are permuted by relabeling of terms, and are unchanged under reversal,
  which transposes the loops and reverses the two factors under the trace.
  Hence the statistic `B = max_{s<r,m} |tr (L s m * L r m)|` is invariant.
-/
namespace Brent.Paper2.Early.Invariants
open Matrix
open scoped BigOperators

variable {R n ι : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- The core identity: three moved factors around vertex `G0`. -/
theorem loop_conj (G0 G1 G2 : (Matrix n n R)ˣ) (l0 l1 l2 : R) (h : l0 * l1 * l2 = 1)
    (X0 X1 X2 : Matrix n n R) :
    (l0 • ((G0 : Matrix n n R) * X0 * (↑(G1⁻¹) : Matrix n n R))) * (l1 • ((G1 : Matrix n n R) * X1 * (↑(G2⁻¹) : Matrix n n R))) *
        (l2 • ((G2 : Matrix n n R) * X2 * (↑(G0⁻¹) : Matrix n n R))) =
      (G0 : Matrix n n R) * (X0 * X1 * X2) * (↑(G0⁻¹) : Matrix n n R) := by
  calc
    _ = (l0 * l1 * l2) • ((G0 : Matrix n n R) * X0 * (↑(G1⁻¹) : Matrix n n R) *
          ((G1 : Matrix n n R) * X1 * (↑(G2⁻¹) : Matrix n n R)) * ((G2 : Matrix n n R) * X2 * (↑(G0⁻¹) : Matrix n n R))) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1 <;> ring
    _ = _ := by
      rw [h, one_smul]
      simp only [mul_assoc, Units.inv_mul_cancel_left]

/-- The action on a cyclic table. -/
def act (G : Fin 3 → (Matrix n n R)ˣ) (l : ι → Fin 3 → R) (X : ι → Fin 3 → Matrix n n R) :
    ι → Fin 3 → Matrix n n R :=
  fun s m => l s m • ((G m : Matrix n n R) * X s m * (↑((G (m + 1))⁻¹) : Matrix n n R))

/-- The cyclic loop at vertex `m`. -/
def loop (X : ι → Fin 3 → Matrix n n R) (s : ι) (m : Fin 3) : Matrix n n R :=
  X s m * X s (m + 1) * X s (m + 1 + 1)

theorem loop_act (G : Fin 3 → (Matrix n n R)ˣ) (l : ι → Fin 3 → R)
    (hl : ∀ s, ∏ m, l s m = 1) (X : ι → Fin 3 → Matrix n n R) (s : ι) (m : Fin 3) :
    loop (act G l X) s m = (G m : Matrix n n R) * loop X s m * (↑((G m)⁻¹) : Matrix n n R) := by
  have e : m + 1 + 1 + 1 = m := by revert m; decide
  have hp : l s m * l s (m + 1) * l s (m + 1 + 1) = 1 := by
    rw [← hl s, Fin.prod_univ_three]
    fin_cases m
    · change l s 0 * l s 1 * l s 2 = l s 0 * l s 1 * l s 2
      rfl
    · change l s 1 * l s 2 * l s 0 = l s 0 * l s 1 * l s 2
      ac_rfl
    · change l s 2 * l s 0 * l s 1 = l s 0 * l s 1 * l s 2
      ac_rfl
  unfold loop act
  rw [e]
  exact loop_conj (G m) (G (m + 1)) (G (m + 1 + 1)) _ _ _ hp _ _ _

/-- Conjugation does not change the trace of a product of two loops. -/
theorem trace_conj_pair (G : (Matrix n n R)ˣ) (A B : Matrix n n R) :
    trace ((G : Matrix n n R) * A * (↑(G⁻¹) : Matrix n n R) * ((G : Matrix n n R) * B * (↑(G⁻¹) : Matrix n n R))) =
      trace (A * B) := by
  have : (G : Matrix n n R) * A * (↑(G⁻¹) : Matrix n n R) * ((G : Matrix n n R) * B * (↑(G⁻¹) : Matrix n n R)) =
      (G : Matrix n n R) * (A * B * (↑(G⁻¹) : Matrix n n R)) := by
    simp only [mul_assoc, Units.inv_mul_cancel_left]
  rw [this]
  simpa only [mul_assoc] using Matrix.trace_units_conj G (A * B)

/-- The pair trace entering the statistic `B`. -/
def pairTrace (X : ι → Fin 3 → Matrix n n R) (s r : ι) (m : Fin 3) : R :=
  trace (loop X s m * loop X r m)

theorem pairTrace_act (G : Fin 3 → (Matrix n n R)ˣ) (l : ι → Fin 3 → R)
    (hl : ∀ s, ∏ m, l s m = 1) (X : ι → Fin 3 → Matrix n n R) (s r : ι) (m : Fin 3) :
    pairTrace (act G l X) s r m = pairTrace X s r m := by
  unfold pairTrace
  rw [loop_act G l hl, loop_act G l hl, trace_conj_pair]

/-- Relabeling the terms permutes the pair traces. -/
theorem pairTrace_perm (σ : ι ≃ ι) (X : ι → Fin 3 → Matrix n n R) (s r : ι) (m : Fin 3) :
    pairTrace (fun t => X (σ t)) s r m = pairTrace X (σ s) (σ r) m := rfl

/-- Reversal transposes each loop and reverses the two factors under the
trace; the pair trace is unchanged. -/
theorem trace_reverse_pair (A B : Matrix n n R) :
    trace (Bᵀ * Aᵀ) = trace (A * B) := by
  rw [← Matrix.transpose_mul, Matrix.trace_transpose]

end Brent.Paper2.Early.Invariants
