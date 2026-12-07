import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.ENat.Basic

/-! The pinned Mathlib rank_submatrix_le only accepts an equivalence
of column types. General rectangular minors use eRank monotonicity,
then return to the finite natural-valued rank. -/
namespace Brent.PackedRank

theorem rank_submatrix_le_of_maps {K : Type*} [Field K]
    {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
    (M : Matrix ι κ K) (f : ι' → ι) (g : κ' → κ) :
    (M.submatrix f g).rank ≤ M.rank := by
  have hfin : M.eRank ≠ ⊤ := ne_of_lt
    (lt_of_le_of_lt (Matrix.eRank_le_card_height M)
      (by simp [ENat.card_eq_coe_fintype_card]))
  simpa only [Matrix.eRank_toNat_eq_rank] using
    ENat.toNat_le_toNat (M.eRank_submatrix_le f g) hfin

end Brent.PackedRank
