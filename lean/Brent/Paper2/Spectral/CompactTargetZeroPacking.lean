import Brent.Paper2.Spectral.CompactTargetZeroData

/-! Block packing preserves the original canonical target. This polynomial
transport is independent of the expensive physical source certificates. -/
namespace Brent.Paper2.Spectral.CanonicalTargets.CompactZero
open Nonlinear.PhysicalSource (H0 H1 Hpoly)
variable {K : Type*} [Field K] [CharZero K]
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def sourceBlocks (A T s r : K) (h : Fin 3) : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) K :=
  match h.val with
  | 0 => Matrix.fromBlocks (H1 (base A T s r)) 0 0 (-H1 (base A T (-s) (-r)))
  | 1 => Matrix.fromBlocks 0 (Hpoly (base A T s r) 2)
    (-Hpoly (base A T (-s) (-r)) 2) 0
  | _ => Matrix.fromBlocks 0 (Hpoly (base A T s r) 3)
    (-Hpoly (base A T (-s) (-r)) 3) 0

theorem reindex_reference (A T s r : K) :
    (target A T s r 0 0).submatrix
        (finSumFinEquiv : Fin 4 ⊕ Fin 4 ≃ Fin 8)
        (finSumFinEquiv : Fin 4 ⊕ Fin 4 ≃ Fin 8) =
      Matrix.fromBlocks (H0 (base A T s r) + H1 (base A T s r)) 0 0
        (-(H0 (base A T (-s) (-r)) + H1 (base A T (-s) (-r)))) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · fin_cases i <;> fin_cases j <;> rfl
  · fin_cases i <;> fin_cases j <;> exact add_zero (0 : K)
  · fin_cases i <;> fin_cases j <;> exact add_zero (0 : K)
  · have he : (target A T s r 0 0).submatrix
          (finSumFinEquiv : Fin 4 ⊕ Fin 4 ≃ Fin 8)
        (finSumFinEquiv : Fin 4 ⊕ Fin 4 ≃ Fin 8)
          (Sum.inr i) (Sum.inr j) =
        -H0 (base A T (-s) (-r)) i j + -H1 (base A T (-s) (-r)) i j := by
      fin_cases i <;> fin_cases j <;> rfl
    rw [he]
    change -H0 (base A T (-s) (-r)) i j + -H1 (base A T (-s) (-r)) i j =
      -(H0 (base A T (-s) (-r)) i j + H1 (base A T (-s) (-r)) i j)
    exact (neg_add _ _).symm

theorem reindex_slice (A T s r : K) (h : Fin 3) :
    (target A T s r 0 h.succ).submatrix
        (finSumFinEquiv : Fin 4 ⊕ Fin 4 ≃ Fin 8)
        (finSumFinEquiv : Fin 4 ⊕ Fin 4 ≃ Fin 8) = sourceBlocks A T s r h := by
  fin_cases h <;> ext i j <;>
    rcases i with i | i <;> rcases j with j | j <;>
    fin_cases i <;> fin_cases j <;> rfl

theorem scaled_product_of_certificates (A T s r : K)
    (h0 : ∀ s r, K0 A T s r * (H0 (base A T s r) + H1 (base A T s r)) =
      D A T s r • H1 (base A T s r))
    (h1 : ∀ s r, K1 A T s r * (H0 (base A T (-s) (-r)) + H1 (base A T (-s) (-r))) =
      (-D A T s r) • Hpoly (base A T s r) 2)
    (h2 : ∀ s r, K2 A T s r * (H0 (base A T (-s) (-r)) + H1 (base A T (-s) (-r))) =
      (-D A T s r) • Hpoly (base A T s r) 3)
    (h : Fin 3) :
    numerator A T s r h * target A T s r 0 0 =
      D A T s r • target A T s r 0 h.succ := by
  apply eq_of_reindex
  let e : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv
  rw [← Matrix.submatrix_mul_equiv _ _ e e e,
    reindex_numerator, reindex_reference]
  change _ = D A T s r • (target A T s r 0 h.succ).submatrix e e
  rw [reindex_slice]
  have hf0 := h0 (-s) (-r)
  have hf1 := h1 (-s) (-r)
  have hf2 := h2 (-s) (-r)
  simp only [D_flip, neg_neg] at hf0 hf1 hf2
  fin_cases h <;> simp only [blocks, sourceBlocks]
  all_goals
    simp only [Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul,
      mul_zero, zero_mul, zero_add, add_zero, neg_mul, mul_neg, neg_neg,
      smul_zero, smul_neg, h0, h1, h2,
      hf0, hf1, hf2, D_flip, neg_smul, neg_neg]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.fromBlocks, Matrix.neg_apply]

end Brent.Paper2.Spectral.CanonicalTargets.CompactZero
