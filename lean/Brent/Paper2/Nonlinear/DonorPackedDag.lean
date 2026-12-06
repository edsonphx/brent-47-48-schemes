import Brent.Paper2.Nonlinear.DonorPackedContent

/-! Bounded, exact memoized replay of the physical coefficient circuit.
The cache is shared by the coefficients of a scalar residual. A key
includes the radix and the entire circuit; a fingerprint is only a
fast rejection test. Every reuse has a structural equality witness.
The proof establishes equivalence with the ordinary tree replay.
This is not an unchecked hash-consing oracle. -/

namespace Brent.Paper2.Nonlinear.DonorPackedDag
open Brent.Paper2.Archive
open DonorPackedTree (Tree Packed)
open DonorPackedSoundness
set_option Elab.async false

deriving instance DecidableEq for DonorSparseInteger.Term
deriving instance DecidableEq for DonorPackedTree.Tree

-- Use a fully reducible Nat fingerprint, not an opaque runtime hash.
private def mix (a b : Nat) : Nat := (65599 * a + b + 17) % 4294967291

def fingerprint : Tree → Nat
  | .leaf p => p.foldl (fun h t => mix (mix h t.key)
      (2 * t.coeff.natAbs + if t.coeff < 0 then 1 else 0)) 7
  | .add a b => mix (mix 11 (fingerprint a)) (fingerprint b)
  | .sub a b => mix (mix 13 (fingerprint a)) (fingerprint b)
  | .mul a b => mix (mix 17 (fingerprint a)) (fingerprint b)

structure Entry where
  bits : Nat
  fingerprint : Nat
  tree : Tree
  value : Packed

abbrev Cache := List Entry

def Valid (c : Cache) : Prop :=
  ∀ e ∈ c, e.value = DonorPackedTree.packedBits e.bits e.tree

def lookup (bits : Nat) (fp : Nat) (t : Tree) : Cache → Option Packed
  | [] => none
  | e :: es =>
    if e.bits = bits ∧ e.fingerprint = fp ∧ e.tree = t then some e.value
    else lookup bits fp t es

theorem lookup_sound (bits : Nat) (fp : Nat) (t : Tree) (c : Cache)
    (hc : Valid c) (v : Packed) (h : lookup bits fp t c = some v) :
    v = DonorPackedTree.packedBits bits t := by
  induction c with
  | nil => simp [lookup] at h
  | cons e es ih =>
    simp only [lookup] at h
    split at h
    · rename_i he
      have hv := Option.some.inj h
      have hval := hc e (by simp)
      rw [← hv, hval, he.1, he.2.2]
    · exact ih (fun u hu => hc u (by simp [hu])) h

private theorem valid_cons (e : Entry) (c : Cache)
    (he : e.value = DonorPackedTree.packedBits e.bits e.tree)
    (hc : Valid c) : Valid (e :: c) := by
  intro u hu
  rcases List.mem_cons.mp hu with h | h
  · subst u
    exact he
  · exact hc u h

private theorem valid_take (c : Cache) (n : Nat) (hc : Valid c) :
    Valid (c.take n) := by
  intro e he
  exact hc e (List.mem_of_mem_take he)

/-- The cache is local to one scalar theorem and is capped at 512
entries. Eviction changes only performance, never certificate validity. -/
def remember (bits : Nat) (t : Tree) (c : Cache)
    (body : Unit → Packed × Cache) : Packed × Cache :=
  let fp := fingerprint t
  match lookup bits fp t c with
  | some v => (v, c)
  | none =>
    let r := body ()
    (r.1, (⟨bits, fp, t, r.1⟩ :: r.2).take 512)

private theorem remember_sound (bits : Nat) (t : Tree) (c : Cache)
    (body : Unit → Packed × Cache) (hc : Valid c)
    (hb : (body ()).1 = DonorPackedTree.packedBits bits t ∧ Valid (body ()).2) :
    (remember bits t c body).1 = DonorPackedTree.packedBits bits t ∧
      Valid (remember bits t c body).2 := by
  unfold remember
  split
  · rename_i v h
    exact ⟨lookup_sound bits (fingerprint t) t c hc v h, hc⟩
  · exact ⟨hb.1, valid_take _ _ (valid_cons _ _ hb.1 hb.2)⟩

def replay (bits : Nat) : Tree → Cache → Packed × Cache
  | .leaf p, c => remember bits (.leaf p) c fun _ =>
      (DonorPackedTree.packLeafBits bits p, c)
  | .add a b, c => remember bits (.add a b) c fun _ =>
      let ra := replay bits a c
      let rb := replay bits b ra.2
      (DonorPackedTree.packedAddBits bits ra.1 rb.1, rb.2)
  | .sub a b, c => remember bits (.sub a b) c fun _ =>
      let ra := replay bits a c
      let rb := replay bits b ra.2
      (DonorPackedTree.packedSubBits bits ra.1 rb.1, rb.2)
  | .mul a b, c => remember bits (.mul a b) c fun _ =>
      let ra := replay bits a c
      let rb := replay bits b ra.2
      (DonorPackedTree.packedMul ra.1 rb.1, rb.2)

theorem replay_sound (bits : Nat) (t : Tree) (c : Cache) (hc : Valid c) :
    (replay bits t c).1 = DonorPackedTree.packedBits bits t ∧
      Valid (replay bits t c).2 := by
  induction t generalizing c with
  | leaf p =>
    simp only [replay]
    apply remember_sound bits _ _ _ hc
    exact ⟨rfl, hc⟩
  | add a b ha hb =>
    simp only [replay]
    apply remember_sound bits _ _ _ hc
    have ha' := ha c hc
    have hb' := hb (replay bits a c).2 ha'.2
    constructor
    · change DonorPackedTree.packedAddBits bits (replay bits a c).1
        (replay bits b (replay bits a c).2).1 = _
      simp only [ha'.1, hb'.1, DonorPackedTree.packedBits]
    · exact hb'.2
  | sub a b ha hb =>
    simp only [replay]
    apply remember_sound bits _ _ _ hc
    have ha' := ha c hc
    have hb' := hb (replay bits a c).2 ha'.2
    constructor
    · change DonorPackedTree.packedSubBits bits (replay bits a c).1
        (replay bits b (replay bits a c).2).1 = _
      simp only [ha'.1, hb'.1, DonorPackedTree.packedBits]
    · exact hb'.2
  | mul a b ha hb =>
    simp only [replay]
    apply remember_sound bits _ _ _ hc
    have ha' := ha c hc
    have hb' := hb (replay bits a c).2 ha'.2
    constructor
    · change DonorPackedTree.packedMul (replay bits a c).1
        (replay bits b (replay bits a c).2).1 = _
      simp only [ha'.1, hb'.1, DonorPackedTree.packedBits]
    · exact hb'.2

/-- Radix-dependent values may be reused only at precisely that radix. -/
def checkCached (t : Tree) (c : Cache) : Bool × Cache :=
  let b := DonorPackedSlice.bound t
  let g := DonorPackedContent.positiveContent t
  let n := DonorPackedContent.bitsOf b g
  let B : ℤ := 2 ^ n
  let box := DonorPackedTree.box t
  let r := replay n t c
  (decide (1 < B ∧ 0 < g ∧ b < g * B ∧ WidthOK box.lo box.hi) &&
    decide (r.1.value = 0), r.2)

theorem checkCached_sound (t : Tree) (c : Cache) (hc : Valid c) :
    (checkCached t c).1 = DonorPackedContent.check t ∧ Valid (checkCached t c).2 := by
  have h := replay_sound (DonorPackedContent.bits t) t c hc
  constructor
  · exact congrArg (fun v : Packed =>
      decide (1 < DonorPackedContent.radix t ∧ 0 < DonorPackedContent.positiveContent t ∧
        DonorPackedSlice.bound t < DonorPackedContent.positiveContent t * DonorPackedContent.radix t ∧
        WidthOK (DonorPackedTree.box t).lo (DonorPackedTree.box t).hi) &&
          decide (v.value = 0)) h.1
  · exact h.2

theorem empty_valid : Valid [] := by
  intro e he
  simp at he

end Brent.Paper2.Nonlinear.DonorPackedDag
