import Brent.Paper2.GenericRestricted.Configurations
import Brent.RankCertificate
import Brent.Arithmetic.PackedNaturalDot

/-! A prime-101 certificate checker for square minors. Unlike the two-bit
F2/F3 checker, all residues here are decoded into ZMod 101. The packed
integers are merely witness storage; the row relations, earlier-row
conditions, triangular zeros and nonzero pivots are all checked.
No determinant expansion or externally supplied rank is trusted. -/
namespace Brent.Paper2.GenericRestricted
open Brent
open scoped BigOperators

local instance : Fact (Nat.Prime 101) := ⟨by norm_num⟩
abbrev F := ZMod 101

def digit7 (a k : Nat) : Nat :=
  Brent.Arithmetic.PackedNaturalDot.digit 7 a k

structure MinorTrace (n : Nat) where
  /-- Packed upper-triangular tails, starting at the diagonal. -/
  rows : Fin n → Nat
  operations : Fin n → List (Fin n × Nat)

/-- Operations are packed as 17-bit (10-bit index, 7-bit coefficient)
pairs, least significant pair first. Each declared count is checked
through the decoded row identity, so truncation cannot certify a false rank. -/
def unpackOperations (n : Nat) [NeZero n] (count word : Nat) :
    List (Fin n × Nat) :=
  (List.range count).map fun k =>
    (Fin.ofNat n ((word >>> (17*k)) % 1024),
      (word >>> (17*k+10)) % 128)

def traceOfArrays (n : Nat) [NeZero n]
    (rows : Array Nat) (ops : Array (Nat × Nat)) : MinorTrace n where
  rows i := rows.getD i.val 0
  operations i :=
    let a := ops.getD i.val (0,0)
    unpackOperations n a.1 a.2

def reducedNat {n : Nat} (t : MinorTrace n) (i j : Fin n) : Nat :=
  if j < i then 0 else digit7 (t.rows i) (j.val-i.val)

def reduced {n : Nat} (t : MinorTrace n) (i j : Fin n) : F :=
  (reducedNat t i j : F)

def fieldSteps {n : Nat} (t : MinorTrace n) (i : Fin n) :
    List (Fin n × F) :=
  (t.operations i).map fun (j,c) => (j,(c : F))

def replayEntry {n : Nat} (t : MinorTrace n) (i j : Fin n) : F :=
  ((fieldSteps t i).map fun (k,c) => c * reduced t k j).sum

/-- All products and sums in the replay check are natural-number
operations. Reduction modulo 101 occurs once per residual coordinate.
The soundness lemma casts the exact natural sum into the finite field. -/
def replayNatural {n : Nat} (t : MinorTrace n) (i j : Fin n) : Nat :=
  ((t.operations i).map fun (k,c) => c * reducedNat t k j).sum

theorem replayEntry_eq_natCast {n : Nat} (t : MinorTrace n) (i j : Fin n) :
    replayEntry t i j = (replayNatural t i j : F) := by
  unfold replayEntry fieldSteps replayNatural reduced
  rw [Nat.cast_list_sum]
  simp only [List.map_map,Function.comp_def,Nat.cast_mul]

def rowCheck {n : Nat} (M : Matrix (Fin n) (Fin n) F)
    (t : MinorTrace n) (i : Fin n) : Prop :=
  (t.operations i).all (fun a => decide (a.1 < i)) = true ∧
  (∀ j : Fin n, (reducedNat t i j + replayNatural t i j) % 101 = (M i j).val) ∧
  reduced t i i ≠ 0 ∧
  (∀ j : Fin n, j < i → reduced t i j = 0)

theorem rowCheck_identity {n : Nat} (M : Matrix (Fin n) (Fin n) F)
    (t : MinorTrace n) (i : Fin n) (h : rowCheck M t i) (j : Fin n) :
    reduced t i j = M i j - replayEntry t i j := by
  have he := congrArg (fun a : Nat => (a : F)) (h.2.1 j)
  rw [ZMod.natCast_mod,Nat.cast_add,← replayEntry_eq_natCast,ZMod.natCast_zmod_val] at he
  change reduced t i j + replayEntry t i j = M i j at he
  exact eq_sub_of_add_eq he

instance {n : Nat} (M : Matrix (Fin n) (Fin n) F)
    (t : MinorTrace n) (i : Fin n) : Decidable (rowCheck M t i) := by
  unfold rowCheck
  infer_instance

theorem trace_row_rank {n : Nat} (M : Matrix (Fin n) (Fin n) F)
    (t : MinorTrace n) (h : ∀ i, rowCheck M t i) : M.rank = n := by
  rw [Matrix.rank_eq_finrank_span_row]
  apply Brent.rowRank_eq_of_elimination (reduced := reduced t)
    (steps := fieldSteps t) (select := id) (pivot := id)
  · intro i a ha
    obtain ⟨⟨k,c⟩, hk, rfl⟩ := List.mem_map.mp ha
    exact of_decide_eq_true (List.all_eq_true.mp (h i).1 _ hk)
  · intro i
    funext j
    simpa only [Matrix.row, Pi.sub_apply, Pi.list_sum_apply, List.map_map,
      Function.comp_def, Pi.smul_apply, smul_eq_mul, replayEntry] using rowCheck_identity M t i (h i) j
  · intro i
    exact (h i).2.2.1
  · intro i j hj
    exact (h i).2.2.2 j hj
  · intro i
    exact Or.inr ⟨i,rfl⟩

/-- A square matrix of full rank has nonzero determinant. -/
theorem det_ne_zero_of_full_rank {n : Nat}
    (M : Matrix (Fin n) (Fin n) F) (h : M.rank = n) : M.det ≠ 0 := by
  have hli : LinearIndependent F M.row := by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    rw [← Matrix.rank_eq_finrank_span_row,h,Fintype.card_fin]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp hli)).ne_zero

theorem det_ne_zero_of_trace {n : Nat} (M : Matrix (Fin n) (Fin n) F)
    (t : MinorTrace n) (h : ∀ i, rowCheck M t i) : M.det ≠ 0 :=
  det_ne_zero_of_full_rank M (trace_row_rank M t h)

/-- Compose bounded checks without replaying the entire trace in one
kernel reduction. All 552 indices are covered exactly once. -/
theorem rowChecks_of_blocks {M : Matrix (Fin 552) (Fin 552) F}
    {t : MinorTrace 552}
    (h : ∀ b : Fin 69, ∀ k : Fin 8,
      rowCheck M t (Fin.ofNat 552 (8*b.val+k.val))) :
    ∀ i, rowCheck M t i := by
  intro i
  let b : Fin 69 := ⟨i.val/8, by have hi := i.isLt; omega⟩
  let k : Fin 8 := ⟨i.val%8, Nat.mod_lt _ (by decide)⟩
  have hi : Fin.ofNat 552 (8*b.val+k.val) = i := by
    apply Fin.ext
    change (8*(i.val/8)+i.val%8)%552 = i.val
    rw [Nat.div_add_mod, Nat.mod_eq_of_lt i.isLt]
  rw [← hi]
  exact h b k

end Brent.Paper2.GenericRestricted
