import Brent.Paper2.RationalUpper

/-!
# The upper bound 151 over every field of characteristic zero (paper.tex, line 224)

Proposition `prop:dimensions` works over `k = Q-bar`: "its tangent dimension
`2304 - 2153 = 151` gives the upper bound". `RationalUpper` proves the bound
over `Q`. Here the same integral minor, whose determinant is prime to 3 and
hence a nonzero integer, stays nonzero in every field of characteristic zero,
so the bound holds over `Q-bar` and over every other such field.
-/
namespace Brent.Paper2.Early.UpperBound
open Brent.Paper2

variable (K : Type*) [Field K] [CharZero K]

theorem sixteen_ne_zero : (16 : K) ≠ 0 := by norm_num

theorem dps48_solves_charZero : (dps48 K).Solves := dps48_solves K (sixteen_ne_zero K)

/-- The local ring of the ordered Brent scheme over `K` at DPS48. -/
noncomputable abbrev LocalRingOver :=
  PointLocalRing (dps48 K) (dps48_solves_charZero K)

theorem scaled_jacobian_rank_ge : 2153 ≤ (JInt.map (Int.cast : Int → K)).rank := by
  obtain ⟨eqn, col, _, _, h⟩ := exists_integral_minor
  by_contra hbad
  have hz := Census.Minors.det_submatrix_eq_zero
    (JInt.map (Int.cast : Int → K)) eqn col (by omega)
  change ((JInt.submatrix eqn col).map (Int.cast : Int → K)).det = 0 at hz
  rw [← Int.cast_det] at hz
  have hint : (JInt.submatrix eqn col).det = 0 := by exact_mod_cast hz
  apply h
  rw [hint]
  exact dvd_zero (3 : Int)

def jacScaleK (x : V48) : K :=
  match x.2.1 with | .u => 16 | .v => 16 | .w => 1

theorem scaled_column_eq (x : V48) :
    (JInt.map (Int.cast : Int → K)).col x =
      jacScaleK K x • (fun e : E48 => (dps48 K).jacobianColumn x e.1 e.2.1 e.2.2) := by
  funext e
  obtain ⟨s, m, a⟩ := x
  cases m with
  | u =>
    by_cases h : a = e.1 <;>
      simp [JInt, jacScaleK, Decomposition.jacobianColumn_eq, dps48,
        Matrix.col, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, h] <;> ring
  | v =>
    by_cases h : a = e.2.1 <;>
      simp [JInt, jacScaleK, Decomposition.jacobianColumn_eq, dps48,
        Matrix.col, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, h] <;> ring
  | w =>
    by_cases h : a = e.2.2 <;>
      simp [JInt, jacScaleK, Decomposition.jacobianColumn_eq, dps48,
        Matrix.col, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, h] <;> ring

theorem jacobian_rank_ge :
    2153 ≤ Module.finrank K (Submodule.span K (Set.range
      (fun x : V48 => fun e : E48 => (dps48 K).jacobianColumn x e.1 e.2.1 e.2.2))) := by
  have hle : Submodule.span K (Set.range (JInt.map (Int.cast : Int → K)).col) ≤
      Submodule.span K (Set.range (fun x : V48 => fun e : E48 =>
        (dps48 K).jacobianColumn x e.1 e.2.1 e.2.2)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    rw [scaled_column_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  exact (by rw [← Matrix.rank_eq_finrank_span_cols]; exact scaled_jacobian_rank_ge K :
      2153 ≤ Module.finrank K (Submodule.span K
        (Set.range (JInt.map (Int.cast : Int → K)).col))).trans (Submodule.finrank_mono hle)

/-- `dim_p Brent_{48,K} ≤ 151` for every field `K` of characteristic zero,
in particular `K = Q-bar`. -/
theorem localDimension_le_151 : ringKrullDim (LocalRingOver K) ≤ 151 := by
  have h := pointLocalDimension_le (dps48 K) (dps48_solves_charZero K)
  rw [variable_count_48] at h
  exact h.trans (WithBot.coe_le_coe.mpr (ENat.coe_le_coe.mpr
    (by have := jacobian_rank_ge K; omega)))

end Brent.Paper2.Early.UpperBound
