import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Ring

/-! Split first-mode flattening. The paired rank-one products have an
explicit dual frame, so the factor matrix and flattening determine one
another by right multiplication. No field or reducedness is required. -/
namespace Brent.Paper2.Spectral.PairedFrames
open scoped BigOperators

variable {R I J : Type*} [CommRing R] [Fintype I] [DecidableEq I]

def pairRows (B C : Matrix I I R) : Matrix I (I × I) R :=
  fun s ij => B ij.1 s * C s ij.2

def pairDual (L D : Matrix I I R) : Matrix (I × I) I R :=
  fun ij t => L t ij.1 * D ij.2 t

theorem pair_right_inverse (B C L D : Matrix I I R)
    (hB : L * B = 1) (hC : C * D = 1) :
    pairRows B C * pairDual L D = 1 := by
  ext s t
  calc
    (pairRows B C * pairDual L D) s t =
        (∑ i : I, L t i * B i s) * (∑ j : I, C s j * D j t) := by
      simp only [Matrix.mul_apply,pairRows,pairDual,Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = (L * B) t s * (C * D) s t := rfl
    _ = (1 : Matrix I I R) s t := by
      rw [hB,hC]
      by_cases h : s = t
      · subst t; simp
      · simp [Matrix.one_apply,h,Ne.symm h]

def flatten (A : Matrix J I R) (B C : Matrix I I R) :
    Matrix J (I × I) R := A * pairRows B C

theorem flatten_entry (A : Matrix J I R) (B C : Matrix I I R)
    (k : J) (i j : I) :
    flatten A B C k (i,j) = ∑ s : I, A k s * B i s * C s j := by
  simp only [flatten,Matrix.mul_apply,pairRows]
  apply Finset.sum_congr rfl
  intro s _
  ring

theorem recover_factor_matrix (A : Matrix J I R)
    (B C L D : Matrix I I R) (hB : L*B=1) (hC : C*D=1) :
    flatten A B C * pairDual L D = A := by
  rw [flatten,Matrix.mul_assoc,pair_right_inverse B C L D hB hC,Matrix.mul_one]

/-- A common first-mode linear map kills the flattening exactly when it
kills the ordered first factors. This is a split, ring-valued rank test. -/
theorem left_annihilator_iff {K : Type*} [Fintype J]
    (X : Matrix K J R) (A : Matrix J I R)
    (B C L D : Matrix I I R) (hB : L*B=1) (hC : C*D=1) :
    X * flatten A B C = 0 ↔ X*A=0 := by
  constructor
  · intro h
    calc
      X*A = X*(flatten A B C * pairDual L D) := by
        rw [recover_factor_matrix A B C L D hB hC]
      _ = (X*flatten A B C)*pairDual L D := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [h,Matrix.zero_mul]
  · intro h
    rw [flatten,← Matrix.mul_assoc,h,Matrix.zero_mul]

end Brent.Paper2.Spectral.PairedFrames
