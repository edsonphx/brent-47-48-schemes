import Brent.Paper2.Residual.GaussianEliminationInvariant
import Brent.Paper2.Residual.GaussianEliminationPreparation
import Brent.LinearAlgebra.GaussianPivot

/-! The exact array update refines the matrix row operations. This connects
shape, the common left multiplier, and the identity prefix after one pivot. -/
namespace Brent.Paper2.Residual.GaussianEliminationStages

variable {F : Type*} [Field F] [DecidableEq F]
private local instance : Inhabited F := ⟨0⟩

open Brent.LinearAlgebra GaussianPivot

theorem leftBlock_preparedRows (n : Nat) (k r : Fin n) (a : Rows F)
    (ha : AugmentedShape n a) :
    leftBlock n (preparedRows k.val r.val a) =
      prepare (leftBlock n a r k) k r (leftBlock n a) := by
  funext i j
  have hj : j.val < 2 * n := by omega
  have h := preparedRows_get_entry n k.val r.val i.val j.val a ha i.isLt r.isLt hj
  simpa only [leftBlock, prepare, Fin.ext_iff, div_eq_mul_inv, mul_comm] using h

theorem rightBlock_preparedRows (n : Nat) (k r : Fin n) (a : Rows F)
    (ha : AugmentedShape n a) :
    rightBlock n (preparedRows k.val r.val a) =
      prepare (leftBlock n a r k) k r (rightBlock n a) := by
  funext i j
  have hj : n + j.val < 2 * n := by omega
  have h := preparedRows_get_entry n k.val r.val i.val (n + j.val) a
    ha i.isLt r.isLt hj
  simpa only [rightBlock, leftBlock, prepare, Fin.ext_iff, div_eq_mul_inv, mul_comm] using h

theorem leftBlock_eliminateAt (n : Nat) (k r : Fin n) (a : Rows F)
    (ha : a.size = n) :
    leftBlock n (eliminateAt n k.val r.val a) =
      subtractRows k (columnCoefficients k (leftBlock n (preparedRows k.val r.val a)))
        (leftBlock n (preparedRows k.val r.val a)) := by
  funext i j
  have hj : j.val < 2 * n := by omega
  have h := eliminateAt_get_entry n k.val r.val i.val j.val a ha i.isLt hj
  by_cases hik : i = k
  · subst i
    simpa only [leftBlock, subtractRows, columnCoefficients, if_pos rfl,
      ite_true, zero_mul, sub_zero] using h
  · have hik' : i.val ≠ k.val := fun h => hik (Fin.ext h)
    simpa only [leftBlock, subtractRows, columnCoefficients,
      if_neg hik, if_neg hik', ite_false] using h

theorem rightBlock_eliminateAt (n : Nat) (k r : Fin n) (a : Rows F)
    (ha : a.size = n) :
    rightBlock n (eliminateAt n k.val r.val a) =
      subtractRows k (columnCoefficients k (leftBlock n (preparedRows k.val r.val a)))
        (rightBlock n (preparedRows k.val r.val a)) := by
  funext i j
  have hj : n + j.val < 2 * n := by omega
  have h := eliminateAt_get_entry n k.val r.val i.val (n + j.val) a ha i.isLt hj
  by_cases hik : i = k
  · subst i
    simpa only [rightBlock, leftBlock, subtractRows, columnCoefficients,
      if_pos rfl, ite_true, zero_mul, sub_zero] using h
  · have hik' : i.val ≠ k.val := fun h => hik (Fin.ext h)
    simpa only [rightBlock, leftBlock, subtractRows, columnCoefficients,
      if_neg hik, if_neg hik', ite_false] using h

/-- A valid nonzero pivot preserves the exact augmented-state invariant. -/
theorem EliminationInvariant.eliminateAt {n k : Nat}
    {M : Matrix (Fin n) (Fin n) F} {a : Rows F}
    (ha : EliminationInvariant M k a) (hk : k < n) (r : Fin n)
    (hkr : k ≤ r.val) (hp : (a[r.val]!)[k]! ≠ 0) :
    EliminationInvariant M (k + 1) (eliminateAt n k r.val a) := by
  let kf : Fin n := ⟨k, hk⟩
  let p := leftBlock n a r kf
  let A := prepare p kf r (leftBlock n a)
  let L := prepare p kf r (rightBlock n a)
  let c := columnCoefficients kf A
  have hp' : p ≠ 0 := hp
  have hc : c kf = 0 := by simp [c, columnCoefficients]
  have hleft : leftBlock n
      (Brent.Paper2.Residual.GaussianEliminationStages.eliminateAt n k r.val a) =
      subtractRows kf c A := by
    rw [leftBlock_eliminateAt n kf r a ha.shape.1,
      leftBlock_preparedRows n kf r a ha.shape]
  have hright : rightBlock n
      (Brent.Paper2.Residual.GaussianEliminationStages.eliminateAt n k r.val a) =
      subtractRows kf c L := by
    rw [rightBlock_eliminateAt n kf r a ha.shape.1,
      leftBlock_preparedRows n kf r a ha.shape,
      rightBlock_preparedRows n kf r a ha.shape]
  have hrelation : A = L * M := by
    dsimp only [A, L]
    rw [prepare_mul, ha.relation]
  have hdet : A.det ≠ 0 :=
    det_prepare_ne_zero p kf r (leftBlock n a) hp' ha.det_ne_zero
  have hprefix : ∀ i j : Fin n, j.val < kf.val →
      A i j = (1 : Matrix (Fin n) (Fin n) F) i j :=
    prepare_preserves_prefix kf r (leftBlock n a) hkr ha.identity_prefix
  have hnormalized : A kf kf = 1 := prepare_pivot kf r (leftBlock n a) hp'
  refine ⟨ha.shape.eliminateAt k r.val hk r.isLt, ?_, ?_, ?_⟩
  · rw [hleft, hright, subtractRows_mul, ← hrelation]
  · rw [hleft, det_subtractRows kf c A hc]
    exact hdet
  · rw [hleft]
    exact subtractRows_extends_prefix kf A hnormalized hprefix

/-- The exact ordered search and its exact array update always produce the
next invariant state while an unfinished pivot remains. -/
theorem EliminationInvariant.step {n k : Nat}
    {M : Matrix (Fin n) (Fin n) F} {a : Rows F}
    (ha : EliminationInvariant M k a) (hk : k < n) :
    ∃ b : Rows F, pivotStep n k a = some b ∧ EliminationInvariant M (k + 1) b := by
  obtain ⟨r, hchoice, hkr, hr, hp⟩ := ha.pivot_exists hk
  refine ⟨Brent.Paper2.Residual.GaussianEliminationStages.eliminateAt n k r a,
    ?_, ha.eliminateAt hk ⟨r, hr⟩ hkr hp⟩
  simp only [pivotStep, hchoice, Option.map_some]

end Brent.Paper2.Residual.GaussianEliminationStages
