import Brent.Paper2.Nonlinear.DonorPackedFlat

/-! Reference-counted replay of the already interned DAG.
A reference includes every operand occurrence and every requested
root. Last consumers discard their operands. Missing reads fail
closed: the soundness theorem needs no assumption about the reference
counter algorithm, and even a faulty schedule cannot certify zero. -/
namespace Brent.Paper2.Nonlinear.DonorPackedLive
open DonorPackedFlat (Node Cell Graph evalNode read)
set_option Elab.async false

abbrev Values (α : Type) := Array (Option α)

def lookup (v : Values α) (i : Nat) : Option α :=
  (v[i]?).getD none

def Agrees (alg : DonorPackedFlat.Algebra α) (v : Values α) (g : Graph α) : Prop :=
  v.size = g.size ∧ ∀ i a, lookup v i = some a → read alg g i = a

theorem empty_agrees (alg : DonorPackedFlat.Algebra α) :
    Agrees alg (#[] : Values α) (#[] : Graph α) := by
  refine ⟨rfl,?_⟩
  intro i a h
  simp [lookup] at h

def evalLive (alg : DonorPackedFlat.Algebra α) (v : Values α) : Node → Option α
  | .leaf p => some (alg.leaf p)
  | .add a b => do
    let u ← lookup v a
    let w ← lookup v b
    pure (alg.add u w)
  | .sub a b => do
    let u ← lookup v a
    let w ← lookup v b
    pure (alg.sub u w)
  | .mul a b => do
    let u ← lookup v a
    let w ← lookup v b
    pure (alg.mul u w)

theorem evalLive_sound (alg : DonorPackedFlat.Algebra α) (v : Values α) (g : Graph α)
    (hv : Agrees alg v g) (n : Node) (z : α)
    (h : evalLive alg v n = some z) : z = evalNode alg g n := by
  cases n with
  | leaf p => simpa [evalLive,evalNode] using h.symm
  | add a b =>
    cases ha : lookup v a with
    | none => simp [evalLive,ha] at h
    | some u =>
      cases hb : lookup v b with
      | none => simp [evalLive,ha,hb] at h
      | some w =>
        have hu := hv.2 a u ha
        have hw := hv.2 b w hb
        have he : alg.add u w = z := by simpa [evalLive,ha,hb] using h
        simpa only [evalNode,hu,hw] using he.symm
  | sub a b =>
    cases ha : lookup v a with
    | none => simp [evalLive,ha] at h
    | some u =>
      cases hb : lookup v b with
      | none => simp [evalLive,ha,hb] at h
      | some w =>
        have hu := hv.2 a u ha
        have hw := hv.2 b w hb
        have he : alg.sub u w = z := by simpa [evalLive,ha,hb] using h
        simpa only [evalNode,hu,hw] using he.symm
  | mul a b =>
    cases ha : lookup v a with
    | none => simp [evalLive,ha] at h
    | some u =>
      cases hb : lookup v b with
      | none => simp [evalLive,ha,hb] at h
      | some w =>
        have hu := hv.2 a u ha
        have hw := hv.2 b w hb
        have he : alg.mul u w = z := by simpa [evalLive,ha,hb] using h
        simpa only [evalNode,hu,hw] using he.symm

theorem erase_agrees (alg : DonorPackedFlat.Algebra α) (v : Values α) (g : Graph α)
    (hv : Agrees alg v g) (j : Nat) :
    Agrees alg (v.setIfInBounds j none) g := by
  refine ⟨by simpa using hv.1,?_⟩
  intro i a hi
  by_cases h : j=i
  · subst j
    simp only [lookup,Array.getElem?_setIfInBounds_self] at hi
    split at hi <;> simp at hi
  · have h' : lookup v i = some a := by
      simpa only [lookup,Array.getElem?_setIfInBounds_ne h] using hi
    exact hv.2 i a h'

theorem push_agrees (alg : DonorPackedFlat.Algebra α) (v : Values α) (g : Graph α)
    (hv : Agrees alg v g) (n : Node) (a : α)
    (ha : a = evalNode alg g n) :
    Agrees alg (v.push (some a)) (g.push ⟨n,evalNode alg g n⟩) := by
  refine ⟨by simp [hv.1],?_⟩
  intro i z hz
  by_cases hi : i = v.size
  · have he : a=z := by
      simpa [lookup,Array.getElem?_push,hi] using hz
    have hgi : i = g.size := hi.trans hv.1
    rw [read,Array.getElem?_push,if_pos hgi]
    simp only [Option.map_some,Option.getD_some]
    exact ha.symm.trans he
  · have hz' : lookup v i = some z := by
      simpa only [lookup,Array.getElem?_push,if_neg hi] using hz
    have hgi : i≠g.size := fun h => hi (h.trans hv.1.symm)
    unfold read
    rw [Array.getElem?_push,if_neg hgi]
    exact hv.2 i z hz'

structure State (α : Type) where
  values : Values α
  refs : Array Nat

def count (s : State α) (i : Nat) : Nat := s.refs.getD i 0

def discardUnused (s : State α) (i : Nat) : State α :=
  if count s i = 0 then {s with values := s.values.setIfInBounds i none}
  else s

def release (s : State α) (i : Nat) : State α :=
  discardUnused {s with refs := s.refs.modify i (fun k => k-1)} i

theorem discard_agrees (alg : DonorPackedFlat.Algebra α) (s : State α) (g : Graph α)
    (h : Agrees alg s.values g) (i : Nat) :
    Agrees alg (discardUnused s i).values g := by
  unfold discardUnused
  split
  · exact erase_agrees alg s.values g h i
  · exact h

theorem release_agrees (alg : DonorPackedFlat.Algebra α) (s : State α) (g : Graph α)
    (h : Agrees alg s.values g) (i : Nat) :
    Agrees alg (release s i).values g :=
  discard_agrees alg {s with refs := s.refs.modify i (fun k => k-1)} g h i

theorem releaseAll_agrees (alg : DonorPackedFlat.Algebra α) (s : State α) (g : Graph α)
    (h : Agrees alg s.values g) (ids : List Nat) :
    Agrees alg (ids.foldl release s).values g := by
  induction ids generalizing s with
  | nil => exact h
  | cons i ids ih =>
    exact ih (release s i) (release_agrees alg s g h i)

def bump (a : Array Nat) (i : Nat) : Array Nat :=
  a.modify i (·+1)

/-- Root multiplicity is retained even if a root is also an operand.
Repeated operands are counted twice and consumed twice. -/
def referenceCounts (roots : List Nat) (g : Graph β) : Array Nat :=
  let a := roots.foldl bump (Array.replicate g.size 0)
  g.toList.foldl (fun a c => c.key.children.foldl bump a) a

def step (alg : DonorPackedFlat.Algebra α) (s : State α) (n : Node) : Option (State α) := do
  let a ← evalLive alg s.values n
  let i := s.values.size
  let pushed := {s with values := s.values.push (some a)}
  let pruned := n.children.foldl release pushed
  pure (discardUnused pruned i)

theorem step_sound (alg : DonorPackedFlat.Algebra α) (s : State α) (g : Graph α)
    (hs : Agrees alg s.values g) (n : Node) (s' : State α)
    (h : step alg s n = some s') :
    Agrees alg s'.values (g.push ⟨n,evalNode alg g n⟩) := by
  cases he : evalLive alg s.values n with
  | none => simp [step,he] at h
  | some a =>
    have ha := evalLive_sound alg s.values g hs n a he
    have hp := push_agrees alg s.values g hs n a ha
    have hr := releaseAll_agrees alg
      {s with values := s.values.push (some a)} _ hp n.children
    have hd := discard_agrees alg _ _ hr s.values.size
    have hEq : discardUnused
      (n.children.foldl release {s with values := s.values.push (some a)})
      s.values.size = s' := by simpa [step,he] using h
    rw [hEq] at hd
    exact hd

def run (alg : DonorPackedFlat.Algebra α) : List (Cell β) → State α → Option (State α)
  | [],s => some s
  | c::cs,s => do
    let s' ← step alg s c.key
    run alg cs s'

theorem run_sound (alg : DonorPackedFlat.Algebra α) (cs : List (Cell β))
    (s : State α) (g : Graph α) (hs : Agrees alg s.values g)
    (s' : State α) (h : run alg cs s = some s') :
    Agrees alg s'.values
      (cs.foldl (fun acc c => acc.push ⟨c.key,evalNode alg acc c.key⟩) g) := by
  induction cs generalizing s g with
  | nil =>
    have he : s=s' := by simpa [run] using h
    subst s'
    exact hs
  | cons c cs ih =>
    cases he : step alg s c.key with
    | none => simp [run,he] at h
    | some t =>
      have ht := step_sound alg s g hs c.key t he
      have hh : run alg cs t = some s' := by simpa [run,he] using h
      exact ih t _ ht hh

def readRoots (v : Values α) : List Nat → Option (List α)
  | [] => some []
  | i::is => do
    let a ← lookup v i
    let as ← readRoots v is
    pure (a::as)

theorem readRoots_sound (alg : DonorPackedFlat.Algebra α) (v : Values α) (g : Graph α)
    (h : Agrees alg v g) (ids : List Nat) (as : List α)
    (hs : readRoots v ids = some as) : as = ids.map (read alg g) := by
  induction ids generalizing as with
  | nil => simpa [readRoots] using hs.symm
  | cons i ids ih =>
    cases hi : lookup v i with
    | none => simp [readRoots,hi] at hs
    | some a =>
      cases ht : readRoots v ids with
      | none => simp [readRoots,hi,ht] at hs
      | some tail =>
        have he : a::tail=as := by simpa [readRoots,hi,ht] using hs
        rw [← he,List.map_cons,h.2 i a hi,ih tail ht]

def replay (alg : DonorPackedFlat.Algebra α) (roots : List Nat) (g : Graph β) :
    Option (List α) := do
  let s ← run alg g.toList ⟨#[],referenceCounts roots g⟩
  readRoots s.values roots

theorem replay_sound (alg : DonorPackedFlat.Algebra α) (roots : List Nat) (g : Graph β)
    (as : List α) (h : replay alg roots g = some as) :
    as = roots.map (read alg (DonorPackedFlat.replayGraph alg g)) := by
  unfold replay at h
  cases hr : run alg g.toList ⟨#[],referenceCounts roots g⟩ with
  | none => simp [hr] at h
  | some s =>
    have hs := run_sound alg g.toList ⟨#[],referenceCounts roots g⟩ #[]
      (empty_agrees alg) s hr
    exact readRoots_sound alg s.values _ hs roots as (by simpa [hr] using h)

end Brent.Paper2.Nonlinear.DonorPackedLive
