import Brent.Paper2.PackedField
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Field.ZMod

/-! Sparse rectangular right-inverse certificates over F2 and F3.

For the original integer rows A, choose r rows and supply a right inverse
B of width w by r, with zero rows off a chosen nonsingular minor.
The only numerical condition is A_selected * B = I, checked one packed
row at a time. No Gaussian elimination, determinant computation, or
dense matrix product is used in the executable checker.

The witness is untrusted: repeated source coordinates are summed, source
coordinates outside the declared width are ignored, and all supplied
bitplanes are interpreted through the proved packed-field operations.
-/
namespace Brent.PackedRank.RightInverse
open scoped BigOperators

structure Witness (n w r : Nat) where
  select : Fin r → Fin n
  raw : Fin w → Row

/-- Interpret even malformed overlapping planes via the proved addition.
For F2 the second plane is zero; for F3 every output is disjoint. -/
def normalize (p : Nat) (a : Row) : Row :=
  add p ⟨a.one,0⟩ ⟨0,a.two⟩

theorem normalize_valid (p : Nat) (a : Row) :
    (normalize p a).Valid := by
  apply valid_add <;> simp [Row.Valid]

def digit (p : Nat) (c : Int) : Fin 3 :=
  if c % (p : Int) = 1 then 1
  else if c % (p : Int) = 2 then 2 else 0

theorem digit_cast {p : Nat} (hp : p = 2 ∨ p = 3) (c : Int) :
    ((digit p c).val : ZMod p) = (c : ZMod p) := by
  have hc : ((c % (p : Int) : Int) : ZMod p) = (c : ZMod p) := by
    have h := congrArg (fun a : Int => (a : ZMod p)) (Int.emod_add_ediv c (p : Int))
    push_cast at h
    simpa using h
  have hp0 : (0 : Int) < p := by rcases hp with rfl | rfl <;> decide
  have hlo := Int.emod_nonneg c (ne_of_gt hp0)
  have hhi := Int.emod_lt_of_pos c hp0
  have hcases : c % (p : Int) = 0 ∨ c % (p : Int) = 1 ∨
      c % (p : Int) = 2 := by
    rcases hp with rfl | rfl <;> omega
  rcases hcases with h | h | h <;> simpa [digit,h] using hc

/-- Multiply an original sparse row by the zero-padded inverse.
There is no scan across the dense inverse columns. -/
def applySparse {w : Nat} (p : Nat) (B : Fin w → Row) :
    SparseRow.Row → Row
  | [] => zero
  | (j,c)::xs =>
    if hj : j < w then
      add p (scale p (digit p c) (B ⟨j,hj⟩)) (applySparse p B xs)
    else applySparse p B xs

theorem applySparse_valid {w : Nat} (p : Nat) (B : Fin w → Row)
    (hB : ∀ j, (B j).Valid) (xs : SparseRow.Row) :
    (applySparse p B xs).Valid := by
  induction xs with
  | nil => exact valid_zero
  | cons a xs ih =>
    rcases a with ⟨j,c⟩
    by_cases hj : j < w
    · rw [applySparse,dif_pos hj]
      exact valid_add p (valid_scale p (digit p c) (hB _)) ih
    · simpa only [applySparse,dif_neg hj] using ih

theorem applySparse_value {w p : Nat} (hp : p = 2 ∨ p = 3)
    (B : Fin w → Row) (hB : ∀ j, (B j).Valid)
    (xs : SparseRow.Row) (k : Nat) :
    value p (applySparse p B xs) k =
      ∑ j : Fin w, (SparseRow.coefficient j.val xs : ZMod p) * value p (B j) k := by
  induction xs with
  | nil => simp [applySparse,SparseRow.coefficient]
  | cons a xs ih =>
    rcases a with ⟨i,c⟩
    have hsum :
        (∑ j : Fin w, (SparseRow.coefficient j.val ((i,c)::xs) : ZMod p) *
          value p (B j) k) =
        (∑ j : Fin w, ((if i = j.val then c else 0 : Int) : ZMod p) *
          value p (B j) k) +
        ∑ j : Fin w, (SparseRow.coefficient j.val xs : ZMod p) * value p (B j) k := by
      simp only [SparseRow.coefficient,Int.cast_add,add_mul,Finset.sum_add_distrib]
    rw [hsum,← ih]
    by_cases hi : i < w
    · have hone :
          (∑ j : Fin w, ((if i = j.val then c else 0 : Int) : ZMod p) *
            value p (B j) k) = (c : ZMod p) * value p (B ⟨i,hi⟩) k := by
        rw [Finset.sum_eq_single (⟨i,hi⟩ : Fin w)]
        · simp
        · intro j _ hj
          have hn : i ≠ j.val := fun he => hj (Fin.ext he.symm)
          simp [hn]
        · simp
      rw [applySparse,dif_pos hi,value_add hp
        (valid_scale p (digit p c) (hB _)) (applySparse_valid p B hB xs),
        value_scale hp,digit_cast hp,hone]
    · have hzero :
          (∑ j : Fin w, ((if i = j.val then c else 0 : Int) : ZMod p) *
            value p (B j) k) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        have hn : i ≠ j.val := fun he => hi (by simpa [he] using j.isLt)
        simp [hn]
      rw [applySparse,dif_neg hi,hzero,zero_add]

def checkRow {n w r : Nat} (p : Nat) (source : Fin n → SparseRow.Row)
    (t : Witness n w r) (i : Fin r) : Bool :=
  decide (applySparse p (fun j => normalize p (t.raw j)) (source (t.select i)) =
    singleton p i.val 1)

/-- The right-inverse identity is a mathematical rank lower bound, not
an assertion about the untrusted selection or the supplied inverse. -/
theorem rank_lower {n w r p : Nat} [Fact p.Prime] {κ : Type*}
    [Fintype κ] [DecidableEq κ]
    (hp : p = 2 ∨ p = 3) (coord : κ ≃ Fin w)
    (source : Fin n → SparseRow.Row) (t : Witness n w r)
    (h : ∀ i, checkRow p source t i = true) :
    r ≤ Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range
      (fun i => SparseRow.decode (K := ZMod p) (fun j => (coord j).val) (source i)))) := by
  let M : Matrix (Fin n) κ (ZMod p) :=
    fun i j => (SparseRow.coefficient (coord j).val (source i) : ZMod p)
  let A : Matrix (Fin r) (Fin w) (ZMod p) := M.submatrix t.select coord.symm
  let B : Matrix (Fin w) (Fin r) (ZMod p) :=
    fun j k => value p (normalize p (t.raw j)) k.val
  have hAB : A * B = 1 := by
    ext i k
    have he : applySparse p (fun j => normalize p (t.raw j)) (source (t.select i)) =
        singleton p i.val 1 := of_decide_eq_true (h i)
    have hv := congrArg (fun a : Row => value p a k.val) he
    change value p (applySparse p (fun j => normalize p (t.raw j))
      (source (t.select i))) k.val = value p (singleton p i.val 1) k.val at hv
    rw [applySparse_value hp _ (fun j => normalize_valid p (t.raw j)),
      value_singleton hp] at hv
    simpa [A,B,M,Matrix.mul_apply,Matrix.one_apply,Fin.val_inj] using hv
  have hsmall : r ≤ A.rank := by
    have hm := Matrix.rank_mul_le_left A B
    rw [hAB,Matrix.rank_one,Fintype.card_fin] at hm
    exact hm
  have hlarge := hsmall.trans (Matrix.rank_submatrix_le t.select coord.symm M)
  rw [Matrix.rank_eq_finrank_span_row] at hlarge
  exact hlarge

/-- Small independent kernel decisions, assembled without unfolding any
large matrix in a single universal finite decision. -/
theorem all_of_blocks8 {n : Nat} [NeZero n] (f : Fin n → Bool) (m : Nat)
    (hm : n ≤ 8*m)
    (h : ∀ b : Fin m, ∀ j : Fin 8,
      f (Fin.ofNat n (8*b.val+j.val)) = true) :
    ∀ i, f i = true := by
  intro i
  have hil := i.isLt
  let b : Fin m := ⟨i.val / 8, by omega⟩
  let j : Fin 8 := ⟨i.val % 8, Nat.mod_lt _ (by decide)⟩
  have hi : Fin.ofNat n (8*b.val+j.val) = i := by
    apply Fin.ext
    change (8*(i.val/8)+i.val%8)%n = i.val
    rw [Nat.div_add_mod, Nat.mod_eq_of_lt i.isLt]
  rw [← hi]
  exact h b j

theorem all_of_blocks128 {n : Nat} [NeZero n] (f : Fin n → Bool) (m : Nat)
    (hm : n ≤ 128*m)
    (h : ∀ b : Fin m, ∀ j : Fin 128,
      f (Fin.ofNat n (128*b.val+j.val)) = true) :
    ∀ i, f i = true := by
  intro i
  have hil := i.isLt
  let b : Fin m := ⟨i.val / 128, by omega⟩
  let j : Fin 128 := ⟨i.val % 128, Nat.mod_lt _ (by decide)⟩
  have hi : Fin.ofNat n (128*b.val+j.val) = i := by
    apply Fin.ext
    change (128*(i.val/128)+i.val%128)%n = i.val
    rw [Nat.div_add_mod, Nat.mod_eq_of_lt i.isLt]
  rw [← hi]
  exact h b j

end Brent.PackedRank.RightInverse
