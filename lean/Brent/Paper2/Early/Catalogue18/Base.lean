import Brent.Paper2.Residual.InverseReplay
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-!
# Orbit certificates for the DPS48 row of the four-class proposition
# (paper.tex, lines 312-337)

"For the first row, the certificate supplies for each table a cyclic mode
order, 48-term permutation, three nonsingular vertex matrices and 48 triples
of scalars. It checks all factor equalities in (eq:action) over Q, accounting
for the stored denominator of each input tensor."

A stored table is an integral array in the layout of `ofTable` (summand,
mode, row-major entry); its tensor is `c T` for its stored scale `c`.
`cycRaw` gives cyclic matrices as in `equivalence.py`: mode 0 is `u`, mode 1
is `v`, mode 2 is the transpose of `w`. `RawEquivalent A B r q` says that
`B_{σ s, m} = λ_{s,m} G_m A_{s,m+r} G_{m+1}^{-1}` with `∏_m λ_{s,m} = q`.
`rational_of_raw` divides the output mode of each table by its scale and
returns product-one scalings: an equivalence of the rational tables under the
connected group, a cyclic mode rotation and a term permutation.
-/
namespace Brent.Paper2.Early.Catalogue18
open scoped BigOperators

abbrev M := Matrix (Fin 4) (Fin 4) ℚ

/-- Cyclic matrices of a stored integral table. -/
def cycRaw (t : Array Int) (s : Fin 48) (m : Fin 3) : M :=
  fun i j =>
    if m = 2 then ((t.getD (48 * s.val + 32 + 4 * j.val + i.val) 0 : Int) : ℚ)
    else ((t.getD (48 * s.val + 16 * m.val + 4 * i.val + j.val) 0 : Int) : ℚ)

def RawEquivalent (A B : Fin 48 → Fin 3 → M) (r : Fin 3) (q : ℚ) : Prop :=
  ∃ (G : Fin 3 → Mˣ) (l : Fin 48 → Fin 3 → ℚ) (σ : Equiv.Perm (Fin 48)),
    (∀ s, ∏ m, l s m = q) ∧
      ∀ s m, B (σ s) m = l s m • ((G m : M) * A s (m + r) * ↑(G (m + 1))⁻¹)

theorem rawEquivalent_of_gauge (A B : Fin 48 → Fin 3 → M) (r : Fin 3) (q : ℚ)
    (G Gi : Fin 3 → M) (hr : ∀ m, G m * Gi m = 1) (hl : ∀ m, Gi m * G m = 1)
    (l : Fin 48 → Fin 3 → ℚ) (perm : Fin 48 → Fin 48) (hp : Function.Injective perm)
    (hq : ∀ s, l s 0 * l s 1 * l s 2 = q)
    (hg : ∀ s m, l s m • (G m * A s (m + r)) = B (perm s) m * G (m + 1)) :
    RawEquivalent A B r q := by
  let GU : Fin 3 → Mˣ := fun m => ⟨G m, Gi m, hr m, hl m⟩
  refine ⟨GU, l, Equiv.ofBijective perm ⟨hp, Finite.injective_iff_surjective.mp hp⟩,
    fun s => by rw [Fin.prod_univ_three]; exact hq s, ?_⟩
  intro s m
  change B (perm s) m = l s m • (G m * A s (m + r) * Gi (m + 1))
  calc
    B (perm s) m = B (perm s) m * (G (m + 1) * Gi (m + 1)) := by rw [hr, Matrix.mul_one]
    _ = (B (perm s) m * G (m + 1)) * Gi (m + 1) := by rw [Matrix.mul_assoc]
    _ = (l s m • (G m * A s (m + r))) * Gi (m + 1) := by rw [hg]
    _ = l s m • (G m * A s (m + r) * Gi (m + 1)) := by rw [Matrix.smul_mul]

/-- The rational table: the output mode divided by the stored scale. -/
def ratCyc (A : Fin 48 → Fin 3 → M) (c : ℚ) (s : Fin 48) (m : Fin 3) : M :=
  (if m = 2 then c⁻¹ else 1) • A s m

theorem rational_of_raw {A B : Fin 48 → Fin 3 → M} {r : Fin 3} {c d : ℚ}
    (hc : c ≠ 0) (hd : d ≠ 0) (h : RawEquivalent A B r (d / c)) :
    RawEquivalent (ratCyc A c) (ratCyc B d) r 1 := by
  obtain ⟨G, l, σ, hprod, heq⟩ := h
  refine ⟨G, fun s m => l s m * (if m + r = 2 then c else 1) * (if m = 2 then d⁻¹ else 1),
    σ, ?_, ?_⟩
  · intro s
    have h3 := hprod s
    rw [Fin.prod_univ_three] at h3
    have key : (l s 0 * l s 1 * l s 2) * c * d⁻¹ = 1 := by
      rw [h3]; field_simp
    rw [Fin.prod_univ_three]
    fin_cases r <;> simp <;> linear_combination key
  · intro s m
    simp only [ratCyc]
    rw [heq s m]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    congr 1
    split_ifs <;> field_simp

end Brent.Paper2.Early.Catalogue18
