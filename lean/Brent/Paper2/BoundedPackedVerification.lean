import Brent.Paper2.PackedTrace
import Mathlib.Data.List.OfFn

/-! Independently checked source slices and exact generator checkpoints.
The shared PackedTrace and PackedField modules are deliberately unchanged. -/
namespace Brent.PackedRank.Bounded

private theorem row_eq_of_value3 {a b : Row} (ha : a.Valid) (hb : b.Valid)
    (h : ∀ k, value 3 a k = value 3 b k) : a = b := by
  have hbits (k : Nat) : a.one.testBit k = b.one.testBit k ∧
      a.two.testBit k = b.two.testBit k := by
    have hda := bit_disjoint ha k
    have hdb := bit_disjoint hb k
    have hv := h k
    revert hda hdb hv
    unfold value bitVal
    cases hA : a.one.testBit k <;> cases hB : a.two.testBit k <;>
      cases hC : b.one.testBit k <;> cases hD : b.two.testBit k <;>
      simp only [hA, hB, hC, hD] <;> decide
  have hone : a.one = b.one := by
    apply Nat.eq_of_testBit_eq
    intro k
    exact (hbits k).1
  have htwo : a.two = b.two := by
    apply Nat.eq_of_testBit_eq
    intro k
    exact (hbits k).2
  cases a
  cases b
  simp_all

private theorem add3_assoc {a b c : Row} (ha : a.Valid) (hb : b.Valid) (hc : c.Valid) :
    add 3 (add 3 a b) c = add 3 a (add 3 b c) := by
  apply row_eq_of_value3 (valid_add 3 (valid_add 3 ha hb) hc)
    (valid_add 3 ha (valid_add 3 hb hc))
  intro k
  have hp : (3 : Nat) = 2 ∨ (3 : Nat) = 3 := Or.inr rfl
  rw [value_add hp (valid_add 3 ha hb) hc, value_add hp ha hb,
    value_add hp ha (valid_add 3 hb hc), value_add hp hb hc, add_assoc]

private theorem add3_zero_left {a : Row} (ha : a.Valid) : add 3 zero a = a := by
  apply row_eq_of_value3 (valid_add 3 valid_zero ha) ha
  intro k
  rw [value_add (Or.inr rfl : (3 : Nat) = 2 ∨ (3 : Nat) = 3) valid_zero ha,
    value_zero, zero_add]

private theorem pack_three_append (xs ys : SparseRow.Row) :
    pack 3 (xs ++ ys) = add 3 (pack 3 xs) (pack 3 ys) := by
  induction xs with
  | nil =>
    exact (add3_zero_left (valid_pack 3 ys)).symm
  | cons a xs ih =>
    rcases a with ⟨j,v⟩
    simp only [List.cons_append, pack, ih]
    exact (add3_assoc (singleton_valid 3 j v) (valid_pack 3 xs) (valid_pack 3 ys)).symm

private theorem pack_filter_flatten3 (xs : List SparseRow.Row) :
    pack 3 (xs.flatten.filter (fun x => x.2 != 0)) =
      (xs.map (fun x => pack 3 (x.filter (fun a => a.2 != 0)))).foldr (add 3) zero := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatten_cons, List.filter_append, pack_three_append, List.map_cons,
      List.foldr_cons, ih]

def index {m k : Nat} (b : Fin m) (j : Fin k) : Fin (m*k) :=
  ⟨b.val*k+j.val, calc
    b.val*k+j.val < (b.val+1)*k :=
      (Nat.add_lt_add_left j.isLt _).trans_eq (by rw [Nat.add_mul, Nat.one_mul])
    _ ≤ m*k := Nat.mul_le_mul_right _ b.isLt⟩

def sourceChunk3 {m k : Nat} (f : Fin (m*k) → Nat × Int) (b : Fin m) : Row :=
  pack 3 (SparseRow.ofIndexed (fun j : Fin k => f (index b j)))

theorem pack_ofIndexed_chunks3 {m k : Nat} (f : Fin (m*k) → Nat × Int) :
    pack 3 (SparseRow.ofIndexed f) =
      (List.ofFn (sourceChunk3 f)).foldr (add 3) zero := by
  unfold sourceChunk3 SparseRow.ofIndexed index
  rw [List.ofFn_mul (m := m) (n := k), pack_filter_flatten3, List.map_ofFn]

/-- Exactly the original generator loop, with its packed source and
incoming state exposed. No modification of PackedRank.buildRaw. -/
def runRows (p width : Nat) (source : Nat → Row) (indices : List Nat)
    (init : RawTrace) : RawTrace := Id.run do
  let mut rows := init.rows
  let mut ops := init.ops
  let mut owners := init.owners
  for i in indices do
    let mut v := source i
    let mut steps : List (Nat × Fin 3) := []
    for _ in List.range (width+1) do
      if supportMask v = 0 then break
      let j := (supportMask v).log2
      match owners.getD j none with
      | none =>
        owners := owners.set! j (some i)
        break
      | some a =>
        let w := rows.getD a zero
        let c : Fin 3 := Fin.ofNat 3 ((valueNat v j * valueNat w j) % p)
        v := sub p v (scale p c w)
        steps := (a,c) :: steps
    rows := rows.push v
    ops := ops.push steps.reverse
  return ⟨rows,ops,owners⟩

theorem buildRaw_eq_runRows {n : Nat} [NeZero n] (p width : Nat)
    (source : Fin n → SparseRow.Row) :
    buildRaw p width source =
      runRows p width (fun i => pack p (source (Fin.ofNat n i))) (List.range n)
        ⟨#[], #[], Array.replicate width none⟩ := by
  rfl

theorem runRows_nil (p width : Nat) (source : Nat → Row) (s : RawTrace) :
    runRows p width source [] s = s := by
  cases s
  rfl

theorem runRows_cons (p width : Nat) (source : Nat → Row)
    (i : Nat) (is : List Nat) (s : RawTrace) :
    runRows p width source (i :: is) s =
      runRows p width source is (runRows p width source [i] s) := by
  cases s
  simp only [runRows, List.forIn_cons, List.forIn_nil] <;> rfl

theorem runRows_append (p width : Nat) (source : Nat → Row)
    (xs ys : List Nat) (s : RawTrace) :
    runRows p width source (xs ++ ys) s =
      runRows p width source ys (runRows p width source xs s) := by
  induction xs generalizing s with
  | nil => simp only [List.nil_append, runRows_nil]
  | cons i xs ih =>
    rw [List.cons_append, runRows_cons, ih, runRows_cons]

private theorem runRows_single_congr (p width : Nat) (a b : Nat → Row)
    (i : Nat) (s : RawTrace) (h : a i = b i) :
    runRows p width a [i] s = runRows p width b [i] s := by
  cases s
  simp only [runRows, List.forIn_cons, List.forIn_nil, h] <;> rfl

theorem runRows_congr (p width : Nat) (a b : Nat → Row)
    (is : List Nat) (s : RawTrace) (h : ∀ i ∈ is, a i = b i) :
    runRows p width a is s = runRows p width b is s := by
  induction is generalizing s with
  | nil => simp only [runRows_nil]
  | cons i is ih =>
    rw [runRows_cons, runRows_cons, runRows_single_congr p width a b i s
      (h i (by simp))]
    exact ih _ (fun j hj => h j (by simp [hj]))

theorem runRows_checkpoints (p width n : Nat) (source : Nat → Row)
    (states : Nat → RawTrace)
    (hs : ∀ i : Fin n, runRows p width source [i.val] (states i.val) =
      states (i.val+1)) :
    runRows p width source (List.range n) (states 0) = states n := by
  have h (k : Nat) (hk : k ≤ n) :
      runRows p width source (List.range k) (states 0) = states k := by
    induction k with
    | zero => simp [runRows_nil]
    | succ k ih =>
      rw [List.range_succ, runRows_append, ih (by omega)]
      exact hs ⟨k,by omega⟩
  exact h n le_rfl

/-- The complete state after k greedy-elimination rows; the owner map
retains precisely the owners established at that checkpoint. -/
def prefix (raw : RawTrace) (k : Nat) : RawTrace where
  rows := raw.rows.extract 0 k
  ops := raw.ops.extract 0 k
  owners := raw.owners.map fun owner =>
    match owner with
    | none => none
    | some i => if i < k then some i else none

/-- Separate the sorted owner list and coverage construction from row lookup.
The old trace constructor is definitionally the same computation. -/
def rawPairs (w : Nat) (raw : RawTrace) : Array (Nat × Nat) :=
  ((List.range w).reverse.filterMap fun j =>
    (raw.owners.getD j none).map fun i => (i,j)).toArray

def rawCover (n r : Nat) [NeZero r] (pairs : Array (Nat × Nat)) :
    Array (Option (Fin r)) := Id.run do
  let mut cover : Array (Option (Fin r)) := Array.replicate n none
  for j in List.range r do
    cover := cover.set! (pairs.getD j (0,0)).1 (some (Fin.ofNat r j))
  return cover

def assemble {n w r : Nat} [NeZero n] [NeZero w] [NeZero r]
    (raw : RawTrace) (pairs : Array (Nat × Nat))
    (coverage : Array (Option (Fin r))) : Trace n w r where
  reduced i := raw.rows.getD i.val zero
  operations i := (raw.ops.getD i.val []).map fun (j,c) => (Fin.ofNat n j,c)
  select i := Fin.ofNat n (pairs.getD i.val (0,0)).1
  pivot i := Fin.ofNat w (pairs.getD i.val (0,0)).2
  cover i := coverage.getD i.val none

theorem traceOfRaw_eq_assemble {n w r : Nat} [NeZero n] [NeZero w] [NeZero r]
    (raw : RawTrace) : (traceOfRaw raw : Trace n w r) =
      assemble raw (rawPairs w raw) (rawCover n r (rawPairs w raw)) := by
  rfl

end Brent.PackedRank.Bounded
