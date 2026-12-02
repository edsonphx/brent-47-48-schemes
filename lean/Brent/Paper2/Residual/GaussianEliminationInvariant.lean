import Brent.Paper2.Residual.GaussianEliminationBlocks
import Brent.LinearAlgebra.IdentityPrefixPivot

/-! Initial, search, and terminal consequences of the exact Gaussian invariant.
Preservation by a pivot step is proved in `GaussianEliminationMatrixStep`. -/
namespace Brent.Paper2.Residual.GaussianEliminationStages

variable {F : Type*} [Field F] [DecidableEq F]
private local instance : Inhabited F := ⟨0⟩

structure EliminationInvariant {n : Nat}
    (M : Matrix (Fin n) (Fin n) F) (k : Nat) (a : Rows F) : Prop where
  shape : AugmentedShape n a
  relation : leftBlock n a = rightBlock n a * M
  det_ne_zero : (leftBlock n a).det ≠ 0
  identity_prefix : ∀ i j : Fin n, j.val < k →
    leftBlock n a i j = (1 : Matrix (Fin n) (Fin n) F) i j

theorem EliminationInvariant.initial {n : Nat}
    (M : Matrix (Fin n) (Fin n) F) (hdet : M.det ≠ 0) :
    EliminationInvariant M 0 (initialRows M) := by
  refine ⟨initialRows_shape M, ?_, ?_, ?_⟩
  · rw [leftBlock_initialRows, rightBlock_initialRows, Matrix.one_mul]
  · simpa only [leftBlock_initialRows] using hdet
  · intro i j hj
    exact False.elim (Nat.not_lt_zero j.val hj)

/-- A pivot exists in the exact ordered search, and the returned row is valid.
The existential witness used to prove nonemptiness does not replace the row
actually returned by `List.find?`. -/
theorem EliminationInvariant.pivot_exists {n k : Nat}
    {M : Matrix (Fin n) (Fin n) F} {a : Rows F}
    (ha : EliminationInvariant M k a) (hk : k < n) :
    ∃ r : Nat, pivotChoice n k a = some r ∧
      k ≤ r ∧ r < n ∧ (a[r]!)[k]! ≠ 0 := by
  obtain ⟨r, hkr, hnz⟩ :=
    Brent.LinearAlgebra.IdentityPrefixPivot.exists_nonzero_of_identity_prefix
      (leftBlock n a) ⟨k, hk⟩ ha.det_ne_zero ha.identity_prefix
  change (a[r.val]!)[k]! ≠ 0 at hnz
  have hex : (pivotChoice n k a).isSome := by
    unfold pivotChoice
    apply List.find?_isSome.mpr
    refine ⟨r.val, List.mem_range.mpr r.isLt, ?_⟩
    simp [hkr, hnz]
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hex
  have hs' := hs
  unfold pivotChoice at hs'
  have hmem := List.mem_of_find?_eq_some hs'
  have htest := List.find?_some hs'
  have hvalid : k ≤ s ∧ (a[s]!)[k]! ≠ 0 := by simpa using htest
  exact ⟨s, hs, hvalid.1, List.mem_range.mp hmem, hvalid.2⟩

theorem EliminationInvariant.leftBlock_complete {n : Nat}
    {M : Matrix (Fin n) (Fin n) F} {a : Rows F}
    (ha : EliminationInvariant M n a) :
    leftBlock n a = (1 : Matrix (Fin n) (Fin n) F) := by
  funext i j
  exact ha.identity_prefix i j j.isLt

/-- Exact successful replay plus its proved terminal invariant yields the
original raw inverse product. No independent inverse is substituted here. -/
theorem inverse_mul_of_replay_invariant {n : Nat}
    (M : Matrix (Fin n) (Fin n) F) (a : Rows F)
    (ha : EliminationInvariant M n a)
    (hreplay : replay n (List.range n) (initialRows M) = some a) :
    InverseReplay.inverse M * M = (1 : Matrix (Fin n) (Fin n) F) := by
  rw [inverse_eq_rightBlock_of_replay M a ha.shape hreplay]
  rw [← ha.relation, ha.leftBlock_complete]

end Brent.Paper2.Residual.GaussianEliminationStages
