import Brent.Paper2.Nonlinear.DonorPackedSoundness
import Mathlib.Data.Int.Bitwise

/-! Lean-only hybrid polynomial certificate. Small products use the
existing exact sparse arithmetic. Larger products retain their circuit
structure and are checked by signed integer packing. The raw expansion
is a specification used exclusively in soundness proofs. -/

namespace Brent.Paper2.Nonlinear.DonorPackedTree
open Brent.Paper2.Archive
open DonorPackedSoundness
abbrev Sparse := DonorSparseInteger.Sparse

inductive Tree where
  | leaf : Sparse → Tree
  | add : Tree → Tree → Tree
  | sub : Tree → Tree → Tree
  | mul : Tree → Tree → Tree

def raw : Tree → Sparse
  | .leaf p => p
  | .add a b => raw a ++ raw b
  | .sub a b => raw a ++ DonorSparseInteger.neg (raw b)
  | .mul a b => DonorSparseInteger.rawMul (raw a) (raw b)

def evaluate {R : Type*} [CommRing R] (x : Fin 6 → R) : Tree → R
  | .leaf p => DonorSparseInteger.denote x p
  | .add a b => evaluate x a + evaluate x b
  | .sub a b => evaluate x a - evaluate x b
  | .mul a b => evaluate x a * evaluate x b

theorem evaluate_raw {R : Type*} [CommRing R] (x : Fin 6 → R) (t : Tree) :
    DonorSparseInteger.denote x (raw t) = evaluate x t := by
  induction t with
  | leaf p => rfl
  | add a b ha hb =>
    simp only [raw,evaluate,DonorSparseInteger.denote_append,ha,hb]
  | sub a b ha hb =>
    simp only [raw,evaluate,DonorSparseInteger.denote_append,
      DonorSparseInteger.denote_neg,ha,hb,sub_eq_add_neg]
  | mul a b ha hb =>
    simp only [raw,evaluate,DonorSparseInteger.denote_rawMul,ha,hb]

def zero : Tree := .leaf []
def one : Tree := .leaf (DonorSparseInteger.natural 1)
def natural (n : Nat) : Tree := .leaf (DonorSparseInteger.natural n)
def atom (i : Fin 6) : Tree := .leaf (DonorSparseInteger.atom i)

def smartAdd (a b : Tree) : Tree :=
  match a,b with
  | .leaf p,.leaf q =>
    if p.length+q.length ≤ 320 then
      let r := DonorSparseInteger.mergeAdd p q
      if r.length ≤ 160 then .leaf r else .add a b
    else .add a b
  | _,_ => .add a b

def smartSub (a b : Tree) : Tree :=
  match a,b with
  | .leaf p,.leaf q =>
    if p.length+q.length ≤ 320 then
      let r := DonorSparseInteger.mergeAdd p (DonorSparseInteger.neg q)
      if r.length ≤ 160 then .leaf r else .sub a b
    else .sub a b
  | _,_ => .sub a b

def smartMul (a b : Tree) : Tree :=
  match a,b with
  | .leaf p,.leaf q =>
    if p.length*q.length ≤ 2560 then
      let r := DonorSparseInteger.mul p q
      if r.length ≤ 160 then .leaf r else .mul a b
    else .mul a b
  | _,_ => .mul a b

def isZero : Tree → Bool
  | .leaf p => p.isEmpty
  | _ => false

/-- Exact identity rules before any sparse multiplication or box union. -/
def addReduced (a b : Tree) : Tree :=
  if isZero a then b else if isZero b then a else smartAdd a b

def subReduced (a b : Tree) : Tree :=
  if isZero b then a else smartSub a b

def mulReduced (a b : Tree) : Tree :=
  if isZero a || isZero b then zero else smartMul a b

section Smart
variable {R : Type*} [CommRing R]

@[simp] theorem evaluate_smartAdd (x : Fin 6 → R) (a b : Tree) :
    evaluate x (smartAdd a b) = evaluate x a + evaluate x b := by
  cases a <;> cases b <;> simp only [smartAdd,evaluate]
  split
  · split <;> simp [evaluate,DonorSparseInteger.denote_mergeAdd]
  · rfl

@[simp] theorem evaluate_smartSub (x : Fin 6 → R) (a b : Tree) :
    evaluate x (smartSub a b) = evaluate x a - evaluate x b := by
  cases a <;> cases b <;> simp only [smartSub,evaluate]
  split
  · split <;> simp [evaluate,DonorSparseInteger.denote_mergeAdd,
      DonorSparseInteger.denote_neg,sub_eq_add_neg]
  · rfl

@[simp] theorem evaluate_smartMul (x : Fin 6 → R) (a b : Tree) :
    evaluate x (smartMul a b) = evaluate x a * evaluate x b := by
  cases a <;> cases b <;> simp only [smartMul,evaluate]
  split
  · split <;> simp [evaluate,DonorSparseInteger.denote_mul]
  · rfl

theorem evaluate_zero_of_isZero (x : Fin 6 → R) (t : Tree)
    (h : isZero t = true) : evaluate x t = 0 := by
  cases t with
  | leaf p =>
    cases p with
    | nil => rfl
    | cons a p => simp [isZero] at h
  | add a b => simp [isZero] at h
  | sub a b => simp [isZero] at h
  | mul a b => simp [isZero] at h

theorem evaluate_addReduced (x : Fin 6 → R) (a b : Tree) :
    evaluate x (addReduced a b) = evaluate x a + evaluate x b := by
  unfold addReduced
  split
  · rename_i h
    rw [evaluate_zero_of_isZero x a h,zero_add]
  · split
    · rename_i h
      rw [evaluate_zero_of_isZero x b h,add_zero]
    · exact evaluate_smartAdd x a b

theorem evaluate_subReduced (x : Fin 6 → R) (a b : Tree) :
    evaluate x (subReduced a b) = evaluate x a - evaluate x b := by
  unfold subReduced
  split
  · rename_i h
    rw [evaluate_zero_of_isZero x b h,sub_zero]
  · exact evaluate_smartSub x a b

theorem evaluate_mulReduced (x : Fin 6 → R) (a b : Tree) :
    evaluate x (mulReduced a b) = evaluate x a * evaluate x b := by
  unfold mulReduced
  split
  · rename_i h
    have hh : isZero a=true ∨ isZero b=true := by
      simpa only [Bool.or_eq_true] using h
    rcases hh with ha | hb
    · simp [zero,evaluate,evaluate_zero_of_isZero x a ha]
    · simp [zero,evaluate,evaluate_zero_of_isZero x b hb]
  · exact evaluate_smartMul x a b

end Smart

theorem l1_append (p q : Sparse) : l1 (p++q) = l1 p+l1 q := by
  simp [l1,List.map_append,List.sum_append]

theorem l1_neg (p : Sparse) : l1 (DonorSparseInteger.neg p)=l1 p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    change |-t.coeff| + l1 (DonorSparseInteger.neg p) = |t.coeff|+l1 p
    rw [abs_neg,ih]

theorem l1_map_mulTerm (t : DonorSparseInteger.Term) (p : Sparse) :
    l1 (p.map (DonorSparseInteger.mulTerm t))=|t.coeff|*l1 p := by
  induction p with
  | nil => simp [l1]
  | cons u p ih =>
    change |t.coeff*u.coeff|+l1 (p.map (DonorSparseInteger.mulTerm t)) =
      |t.coeff|*(|u.coeff|+l1 p)
    rw [abs_mul,ih,mul_add]

theorem l1_rawMul (p q : Sparse) :
    l1 (DonorSparseInteger.rawMul p q)=l1 p*l1 q := by
  induction p with
  | nil => simp [l1,DonorSparseInteger.rawMul]
  | cons t p ih =>
    change l1 (q.map (DonorSparseInteger.mulTerm t) ++
      DonorSparseInteger.rawMul p q)= (|t.coeff|+l1 p)*l1 q
    rw [l1_append,l1_map_mulTerm,ih,add_mul]

def mass : Tree → ℤ
  | .leaf p => l1 p
  | .add a b | .sub a b => mass a+mass b
  | .mul a b => mass a*mass b

theorem mass_eq (t : Tree) : mass t=l1 (raw t) := by
  induction t with
  | leaf p => rfl
  | add a b ha hb => simp only [mass,raw,l1_append,ha,hb]
  | sub a b ha hb => simp only [mass,raw,l1_append,l1_neg,ha,hb]
  | mul a b ha hb => simp only [mass,raw,l1_rawMul,ha,hb]

structure Box where
  lo : Fin 6 → Nat
  hi : Fin 6 → Nat

def point (e : DonorSparseInteger.Exponent) : Box :=
  ⟨vector e,vector e⟩

def join (a b : Box) : Box :=
  ⟨fun i => min (a.lo i) (b.lo i),fun i => max (a.hi i) (b.hi i)⟩

def productBox (a b : Box) : Box :=
  ⟨fun i => a.lo i+b.lo i,fun i => a.hi i+b.hi i⟩

def leafBox : Sparse → Box
  | [] => ⟨fun _ => 0,fun _ => 0⟩
  | [t] => point t.exponent
  | t::u::ts => join (point t.exponent) (leafBox (u::ts))

def box : Tree → Box
  | .leaf p => leafBox p
  | .add a b | .sub a b => join (box a) (box b)
  | .mul a b => productBox (box a) (box b)

def Contains (b : Box) (e : DonorSparseInteger.Exponent) : Prop :=
  ∀ i, b.lo i ≤ vector e i ∧ vector e i ≤ b.hi i

theorem contains_point (e : DonorSparseInteger.Exponent) :
    Contains (point e) e := by intro i; exact ⟨le_rfl,le_rfl⟩

theorem contains_join_left (a b : Box) (e : DonorSparseInteger.Exponent)
    (h : Contains a e) : Contains (join a b) e := by
  intro i
  exact ⟨(min_le_left _ _).trans (h i).1,
    (h i).2.trans (le_max_left _ _)⟩

theorem contains_join_right (a b : Box) (e : DonorSparseInteger.Exponent)
    (h : Contains b e) : Contains (join a b) e := by
  intro i
  exact ⟨(min_le_right _ _).trans (h i).1,
    (h i).2.trans (le_max_right _ _)⟩

theorem vector_add (a b : DonorSparseInteger.Exponent) (i : Fin 6) :
    vector (DonorSparseInteger.addExp a b) i = vector a i + vector b i := by
  fin_cases i <;> rfl

theorem contains_mul (a b : Box) (e f : DonorSparseInteger.Exponent)
    (he : Contains a e) (hf : Contains b f) :
    Contains (productBox a b) (DonorSparseInteger.addExp e f) := by
  intro i
  rw [vector_add]
  exact ⟨Nat.add_le_add (he i).1 (hf i).1,
    Nat.add_le_add (he i).2 (hf i).2⟩

theorem leafBox_contains (p : Sparse) (t : DonorSparseInteger.Term)
    (h : t ∈ p) : Contains (leafBox p) t.exponent := by
  induction p with
  | nil => simp at h
  | cons u p ih =>
    cases p with
    | nil =>
      have he : t=u := by simpa using h
      subst t
      exact contains_point _
    | cons v p =>
      rcases List.mem_cons.mp h with he | ht
      · subst t
        exact contains_join_left _ _ _ (contains_point _)
      · exact contains_join_right _ _ _ (ih ht)

theorem box_contains (t : Tree) (u : DonorSparseInteger.Term)
    (h : u ∈ raw t) : Contains (box t) u.exponent := by
  induction t generalizing u with
  | leaf p => exact leafBox_contains p u h
  | add a b ha hb =>
    rcases List.mem_append.mp h with h | h
    · exact contains_join_left _ _ _ (ha u h)
    · exact contains_join_right _ _ _ (hb u h)
  | sub a b ha hb =>
    rcases List.mem_append.mp h with h | h
    · exact contains_join_left _ _ _ (ha u h)
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      exact contains_join_right _ _ _ (hb v hv)
  | mul a b ha hb =>
    obtain ⟨v,hv,hu⟩ := List.mem_flatMap.mp h
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hu
    exact contains_mul _ _ _ _ (ha v hv) (hb w hw)

theorem support_in_box (t : Tree) (d : E) (h : d ∈ (formal (raw t)).support) :
    InBox (box t).lo (box t).hi d := by
  obtain ⟨u,hu,he⟩ := support_has_term (raw t) d h
  intro i
  rw [← he,exponent_apply]
  exact box_contains t u hu i

/-- Offset representation avoids multiplying by the zero-filled lower
digits. It is an exact representation of an integer, not a truncation. -/
structure Packed where
  value : ℤ
  offset : Nat

def unpack (B : ℤ) (p : Packed) : ℤ := p.value * B^p.offset

def align (B : ℤ) (p : Packed) (s : Nat) : ℤ :=
  p.value*B^(p.offset-s)

theorem align_sound (B : ℤ) (p : Packed) (s : Nat) (h : s ≤ p.offset) :
    align B p s * B^s = unpack B p := by
  unfold align unpack
  rw [mul_assoc,← pow_add,Nat.sub_add_cancel h]

def packedAdd (B : ℤ) (a b : Packed) : Packed :=
  let s := min a.offset b.offset
  ⟨align B a s + align B b s,s⟩

def packedSub (B : ℤ) (a b : Packed) : Packed :=
  let s := min a.offset b.offset
  ⟨align B a s - align B b s,s⟩

def packedMul (a b : Packed) : Packed :=
  ⟨a.value*b.value,a.offset+b.offset⟩

theorem unpack_add (B : ℤ) (a b : Packed) :
    unpack B (packedAdd B a b)=unpack B a+unpack B b := by
  change (align B a (min a.offset b.offset)+align B b (min a.offset b.offset)) *
    B^(min a.offset b.offset)=_
  rw [add_mul,align_sound B a _ (min_le_left _ _),
    align_sound B b _ (min_le_right _ _)]

theorem unpack_sub (B : ℤ) (a b : Packed) :
    unpack B (packedSub B a b)=unpack B a-unpack B b := by
  change (align B a (min a.offset b.offset)-align B b (min a.offset b.offset)) *
    B^(min a.offset b.offset)=_
  rw [sub_mul,align_sound B a _ (min_le_left _ _),
    align_sound B b _ (min_le_right _ _)]

theorem unpack_mul (B : ℤ) (a b : Packed) :
    unpack B (packedMul a b)=unpack B a*unpack B b := by
  simp only [unpack,packedMul,pow_add]
  ring

def termKey (t : DonorSparseInteger.Term) : Nat :=
  1260*t.exponent.a+105*t.exponent.b+t.exponent.c+15*t.exponent.d

def packTerm (t : DonorSparseInteger.Term) : Packed := ⟨t.coeff,termKey t⟩

theorem unpack_term (B : ℤ) (t : DonorSparseInteger.Term) :
    unpack B (packTerm t)=DonorSparseInteger.evalTerm (coordinates B) t := by
  simp [unpack,packTerm,termKey,DonorSparseInteger.evalTerm,
    DonorSparseInteger.monomial,coordinates,pow_add,pow_mul]
  <;> ring

def packLeaf (B : ℤ) : Sparse → Packed
  | [] => ⟨0,0⟩
  | [t] => packTerm t
  | t::u::ts => packedAdd B (packTerm t) (packLeaf B (u::ts))

theorem unpack_leaf (B : ℤ) (p : Sparse) :
    unpack B (packLeaf B p)=DonorSparseInteger.denote (coordinates B) p := by
  induction p with
  | nil => simp [packLeaf,unpack]
  | cons t p ih =>
    cases p with
    | nil =>
      simp only [packLeaf,unpack_term,DonorSparseInteger.denote_cons,
        DonorSparseInteger.denote_nil,add_zero]
    | cons u p =>
      rw [packLeaf,unpack_add,unpack_term,ih,DonorSparseInteger.denote_cons]

def packed (B : ℤ) : Tree → Packed
  | .leaf p => packLeaf B p
  | .add a b => packedAdd B (packed B a) (packed B b)
  | .sub a b => packedSub B (packed B a) (packed B b)
  | .mul a b => packedMul (packed B a) (packed B b)

theorem unpack_packed (B : ℤ) (t : Tree) :
    unpack B (packed B t)=evaluate (coordinates B) t := by
  induction t with
  | leaf p => exact unpack_leaf B p
  | add a b ha hb => simp only [packed,unpack_add,ha,hb,evaluate]
  | sub a b ha hb => simp only [packed,unpack_sub,ha,hb,evaluate]
  | mul a b ha hb => simp only [packed,unpack_mul,ha,hb,evaluate]

/-- The executable specialization uses exact bit shifts rather than
multiplication by a large power of two. -/
/-- At the lower offset the shift is zero. Avoid sending the
already-aligned mantissa through the integer shift operation. -/
def alignBits (bits : Nat) (p : Packed) (s : Nat) : ℤ :=
  if p.offset ≤ s then p.value
  else p.value <<< ((bits*(p.offset-s) : Nat) : ℤ)

theorem alignBits_eq (bits : Nat) (p : Packed) (s : Nat) :
    alignBits bits p s = align ((2 : ℤ)^bits) p s := by
  unfold alignBits
  split
  · rename_i h
    simp [align, Nat.sub_eq_zero_of_le h]
  · rw [Int.shiftLeft_eq_mul_pow]
    simp [align,pow_mul]

def packedAddBits (bits : Nat) (a b : Packed) : Packed :=
  let s := min a.offset b.offset
  ⟨alignBits bits a s+alignBits bits b s,s⟩

def packedSubBits (bits : Nat) (a b : Packed) : Packed :=
  let s := min a.offset b.offset
  ⟨alignBits bits a s-alignBits bits b s,s⟩

theorem packedAddBits_eq (bits : Nat) (a b : Packed) :
    packedAddBits bits a b=packedAdd ((2 : ℤ)^bits) a b := by
  simp only [packedAddBits,packedAdd,alignBits_eq]

theorem packedSubBits_eq (bits : Nat) (a b : Packed) :
    packedSubBits bits a b=packedSub ((2 : ℤ)^bits) a b := by
  simp only [packedSubBits,packedSub,alignBits_eq]

def packLeafBits (bits : Nat) : Sparse → Packed
  | [] => ⟨0,0⟩
  | [t] => packTerm t
  | t::u::ts => packedAddBits bits (packTerm t) (packLeafBits bits (u::ts))

theorem packLeafBits_eq (bits : Nat) (p : Sparse) :
    packLeafBits bits p=packLeaf ((2 : ℤ)^bits) p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    cases p with
    | nil => rfl
    | cons u p =>
      simp only [packLeafBits,packLeaf,packedAddBits_eq,ih]

def packedBits (bits : Nat) : Tree → Packed
  | .leaf p => packLeafBits bits p
  | .add a b => packedAddBits bits (packedBits bits a) (packedBits bits b)
  | .sub a b => packedSubBits bits (packedBits bits a) (packedBits bits b)
  | .mul a b => packedMul (packedBits bits a) (packedBits bits b)

theorem packedBits_eq (bits : Nat) (t : Tree) :
    packedBits bits t=packed ((2 : ℤ)^bits) t := by
  induction t with
  | leaf p => exact packLeafBits_eq bits p
  | add a b ha hb => simp only [packedBits,packed,packedAddBits_eq,ha,hb]
  | sub a b ha hb => simp only [packedBits,packed,packedSubBits_eq,ha,hb]
  | mul a b ha hb => simp only [packedBits,packed,ha,hb]

/-- Conservative, proof-backed radix selection. The bound is checked in
the kernel, so the choice of logarithm algorithm is not trusted. -/
def bits (t : Tree) : Nat := max 1 ((mass t).natAbs.log2+1)

def radix (t : Tree) : ℤ := 2 ^ bits t

def check (t : Tree) : Bool :=
  let B := radix t
  decide (1 < B ∧ mass t < B ∧ WidthOK (box t).lo (box t).hi) &&
    decide ((packedBits (bits t) t).value=0)

/-- This soundness theorem uses the proof-only expansion, never as an
input to the closed computational check. -/
theorem evaluate_zero_of_check {R : Type*} [CommRing R]
    (x : Fin 6 → R) (t : Tree) (h : check t=true) :
    evaluate x t=0 := by
  have hh : (1 < radix t ∧ mass t < radix t ∧ WidthOK (box t).lo (box t).hi) ∧
      (packed (radix t) t).value=0 := by
    simpa [check,Bool.and_eq_true,packedBits_eq,radix] using h
  have hz : MvPolynomial.eval₂Hom (RingHom.id ℤ) (coordinates (radix t))
      (formal (raw t)) = 0 := by
    have hid : Int.castRingHom ℤ = RingHom.id ℤ := by ext n; simp
    rw [← hid,eval_formal,evaluate_raw,← unpack_packed]
    simp [unpack,hh.2]
  have hf := zero_of_packed (formal (raw t)) (radix t) hh.1.1
    (box t).lo (box t).hi hh.1.2.2 (support_in_box t)
    (fun d _ => (coeff_abs_le_l1 (raw t) d).trans_lt
      (by simpa only [mass_eq t] using hh.1.2.1)) hz
  have he := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom R) x) hf
  simpa only [eval_formal,evaluate_raw,map_zero] using he

end Brent.Paper2.Nonlinear.DonorPackedTree
