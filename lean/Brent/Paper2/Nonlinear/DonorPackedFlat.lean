import Brent.Paper2.Nonlinear.DonorPackedContent
import Brent.Paper2.Nonlinear.DonorPackedDag
import Init.Data.Array.Find

/-! Unbounded flat interning of physical coefficient circuits.
A node is keyed by an exact sparse leaf or by an operation and two
earlier node IDs. The graph stores one algebra value per node. The
generic simulation proof applies to any algebra (including slice
metadata and signed integer packing). There is no probabilistic hash
equality, eviction, external oracle, or recursive numerical replay on
a cache hit. All roots share a single append-only graph. -/

namespace Brent.Paper2.Nonlinear.DonorPackedFlat
open Brent.Paper2.Archive
open DonorPackedSoundness
open DonorPackedTree (Tree Packed)
set_option Elab.async false

inductive Node where
  | leaf : S → Node
  | add : Nat → Nat → Node
  | sub : Nat → Nat → Node
  | mul : Nat → Nat → Node
  deriving DecidableEq

def Node.children : Node → List Nat
  | .leaf _ => []
  | .add a b | .sub a b | .mul a b => [a,b]

def Node.Good (n : Node) (limit : Nat) : Prop :=
  ∀ j ∈ n.children, j < limit

structure Algebra (α : Type) where
  leaf : S → α
  add : α → α → α
  sub : α → α → α
  mul : α → α → α

def fold (alg : Algebra α) : Tree → α
  | .leaf p => alg.leaf p
  | .add a b => alg.add (fold alg a) (fold alg b)
  | .sub a b => alg.sub (fold alg a) (fold alg b)
  | .mul a b => alg.mul (fold alg a) (fold alg b)

structure Cell (α : Type) where
  key : Node
  value : α

abbrev Graph (α : Type) := Array (Cell α)

def read (alg : Algebra α) (g : Graph α) (i : Nat) : α :=
  ((g[i]?).map Cell.value).getD (alg.leaf [])

def evalNode (alg : Algebra α) (g : Graph α) : Node → α
  | .leaf p => alg.leaf p
  | .add a b => alg.add (read alg g a) (read alg g b)
  | .sub a b => alg.sub (read alg g a) (read alg g b)
  | .mul a b => alg.mul (read alg g a) (read alg g b)

def Extends (g h : Graph α) : Prop :=
  ∀ i e, g[i]? = some e → h[i]? = some e

theorem extends_refl (g : Graph α) : Extends g g := fun _ _ h => h

theorem extends_trans {g h k : Graph α} (a : Extends g h) (b : Extends h k) :
    Extends g k := fun i e hi => b i e (a i e hi)

theorem extends_size {g h : Graph α} (he : Extends g h) : g.size ≤ h.size := by
  by_contra! hh
  have hz : g[h.size]? = some g[h.size] := Array.getElem?_eq_getElem hh
  have hn := he h.size _ hz
  simp at hn

theorem extends_push (g : Graph α) (e : Cell α) : Extends g (g.push e) := by
  intro i u hu
  obtain ⟨hi, _⟩ := Array.getElem?_eq_some_iff.mp hu
  rw [Array.getElem?_push, if_neg (Nat.ne_of_lt hi)]
  exact hu

theorem read_ext (alg : Algebra α) {g h : Graph α}
    (he : Extends g h) {i : Nat} (hi : i < g.size) :
    read alg h i = read alg g i := by
  have hs : g[i]? = some g[i] := Array.getElem?_eq_getElem hi
  unfold read
  rw [he i _ hs, hs]

theorem evalNode_ext (alg : Algebra α) {g h : Graph α}
    (he : Extends g h) (n : Node) (hn : n.Good g.size) :
    evalNode alg h n = evalNode alg g n := by
  cases n with
  | leaf p => rfl
  | add a b =>
    have ha := read_ext alg he (hn a (by simp [Node.children]))
    have hb := read_ext alg he (hn b (by simp [Node.children]))
    simp only [evalNode, ha, hb]
  | sub a b =>
    have ha := read_ext alg he (hn a (by simp [Node.children]))
    have hb := read_ext alg he (hn b (by simp [Node.children]))
    simp only [evalNode, ha, hb]
  | mul a b =>
    have ha := read_ext alg he (hn a (by simp [Node.children]))
    have hb := read_ext alg he (hn b (by simp [Node.children]))
    simp only [evalNode, ha, hb]

def Valid (alg : Algebra α) (g : Graph α) : Prop :=
  ∀ i e, g[i]? = some e →
    e.key.Good i ∧ e.value = evalNode alg g e.key

theorem empty_valid (alg : Algebra α) : Valid alg #[] := by
  intro i e h
  simp at h

theorem valid_push (alg : Algebra α) (g : Graph α) (hg : Valid alg g)
    (n : Node) (hn : n.Good g.size) :
    Valid alg (g.push ⟨n,evalNode alg g n⟩) := by
  intro i e he
  rw [Array.getElem?_push] at he
  by_cases hi : i = g.size
  · subst i
    simp only [if_pos rfl, Option.some.injEq] at he
    subst e
    exact ⟨hn, (evalNode_ext alg (extends_push g _) n hn).symm⟩
  · rw [if_neg hi] at he
    have he' := hg i e he
    obtain ⟨hit, _⟩ := Array.getElem?_eq_some_iff.mp he
    have good : e.key.Good g.size := fun j hj => (he'.1 j hj).trans hit
    exact ⟨he'.1, he'.2.trans (evalNode_ext alg (extends_push g _) e.key good).symm⟩

def intern (alg : Algebra α) (g : Graph α) (n : Node) : Nat × Graph α :=
  match g.findIdx? (fun e => decide (e.key = n)) with
  | some i => (i,g)
  | none => (g.size, g.push ⟨n, evalNode alg g n⟩)

def Result (alg : Algebra α) (g : Graph α) (v : α) (r : Nat × Graph α) : Prop :=
  Extends g r.2 ∧ Valid alg r.2 ∧ r.1 < r.2.size ∧ read alg r.2 r.1 = v

theorem intern_sound (alg : Algebra α) (g : Graph α) (n : Node)
    (hg : Valid alg g) (hn : n.Good g.size) :
    Result alg g (evalNode alg g n) (intern alg g n) := by
  unfold intern
  split
  · rename_i i hi
    obtain ⟨hit, hkey, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    have hkey' : (g[i]).key = n := of_decide_eq_true hkey
    have hs : g[i]? = some g[i] := Array.getElem?_eq_getElem hit
    have hv := (hg i g[i] hs).2
    refine ⟨extends_refl g, hg, hit, ?_⟩
    simp only [read, hs, Option.map_some, Option.getD_some, hv, hkey']
  · refine ⟨extends_push g _, valid_push alg g hg n hn, by simp, ?_⟩
    simp [read, Array.getElem?_push]

def compile (alg : Algebra α) : Tree → Graph α → Nat × Graph α
  | .leaf p, g => intern alg g (.leaf p)
  | add a b, g =>
    let ra := compile alg a g
    let rb := compile alg b ra.2
    intern alg rb.2 (.add ra.1 rb.1)
  | sub a b, g =>
    let ra := compile alg a g
    let rb := compile alg b ra.2
    intern alg rb.2 (.sub ra.1 rb.1)
  | mul a b, g =>
    let ra := compile alg a g
    let rb := compile alg b ra.2
    intern alg rb.2 (.mul ra.1 rb.1)

theorem compile_sound (alg : Algebra α) (t : Tree) (g : Graph α)
    (hg : Valid alg g) : Result alg g (fold alg t) (compile alg t g) := by
  induction t generalizing g with
  | leaf p =>
    exact intern_sound alg g (.leaf p) hg (by simp [Node.Good, Node.children])
  | add a b ha hb =>
    let ra := compile alg a g
    let rb := compile alg b ra.2
    have hA := ha g hg
    have hB := hb ra.2 hA.2.1
    have hbound : ra.1 < rb.2.size := hA.2.2.1.trans_le (extends_size hB.1)
    have hN : Node.Good (.add ra.1 rb.1) rb.2.size := by
      intro j hj
      simp [Node.children] at hj
      rcases hj with rfl | rfl
      · exact hbound
      · exact hB.2.2.1
    have hC := intern_sound alg rb.2 (.add ra.1 rb.1) hB.2.1 hN
    change Result alg g (fold alg (.add a b)) (intern alg rb.2 (.add ra.1 rb.1))
    refine ⟨extends_trans (extends_trans hA.1 hB.1) hC.1,
      hC.2.1, hC.2.2.1, ?_⟩
    rw [hC.2.2.2]
    change alg.add (read alg rb.2 ra.1) (read alg rb.2 rb.1) =
      alg.add (fold alg a) (fold alg b)
    rw [read_ext alg hB.1 hA.2.2.1, hA.2.2.2, hB.2.2.2]
  | sub a b ha hb =>
    let ra := compile alg a g
    let rb := compile alg b ra.2
    have hA := ha g hg
    have hB := hb ra.2 hA.2.1
    have hbound : ra.1 < rb.2.size := hA.2.2.1.trans_le (extends_size hB.1)
    have hN : Node.Good (.sub ra.1 rb.1) rb.2.size := by
      intro j hj
      simp [Node.children] at hj
      rcases hj with rfl | rfl
      · exact hbound
      · exact hB.2.2.1
    have hC := intern_sound alg rb.2 (.sub ra.1 rb.1) hB.2.1 hN
    change Result alg g (fold alg (.sub a b)) (intern alg rb.2 (.sub ra.1 rb.1))
    refine ⟨extends_trans (extends_trans hA.1 hB.1) hC.1,
      hC.2.1, hC.2.2.1, ?_⟩
    rw [hC.2.2.2]
    change alg.sub (read alg rb.2 ra.1) (read alg rb.2 rb.1) =
      alg.sub (fold alg a) (fold alg b)
    rw [read_ext alg hB.1 hA.2.2.1, hA.2.2.2, hB.2.2.2]
  | mul a b ha hb =>
    let ra := compile alg a g
    let rb := compile alg b ra.2
    have hA := ha g hg
    have hB := hb ra.2 hA.2.1
    have hbound : ra.1 < rb.2.size := hA.2.2.1.trans_le (extends_size hB.1)
    have hN : Node.Good (.mul ra.1 rb.1) rb.2.size := by
      intro j hj
      simp [Node.children] at hj
      rcases hj with rfl | rfl
      · exact hbound
      · exact hB.2.2.1
    have hC := intern_sound alg rb.2 (.mul ra.1 rb.1) hB.2.1 hN
    change Result alg g (fold alg (.mul a b)) (intern alg rb.2 (.mul ra.1 rb.1))
    refine ⟨extends_trans (extends_trans hA.1 hB.1) hC.1,
      hC.2.1, hC.2.2.1, ?_⟩
    rw [hC.2.2.2]
    change alg.mul (read alg rb.2 ra.1) (read alg rb.2 rb.1) =
      alg.mul (fold alg a) (fold alg b)
    rw [read_ext alg hB.1 hA.2.2.1, hA.2.2.2, hB.2.2.2]

/-- Every root is evaluated in the same graph. The compiler retains
all node IDs and values; no entry count limit is imposed. -/
def compileForest (alg : Algebra α) : List Tree → Graph α → List α × Graph α
  | [], g => ([],g)
  | t :: ts, g =>
    let a := compile alg t g
    let b := compileForest alg ts a.2
    (read alg a.2 a.1 :: b.1, b.2)

theorem compileForest_sound (alg : Algebra α) (ts : List Tree) (g : Graph α)
    (hg : Valid alg g) :
    (compileForest alg ts g).1 = ts.map (fold alg) ∧
      Valid alg (compileForest alg ts g).2 ∧ Extends g (compileForest alg ts g).2 := by
  induction ts generalizing g with
  | nil => exact ⟨rfl, hg, extends_refl g⟩
  | cons t ts ih =>
    have ha := compile_sound alg t g hg
    have hb := ih (compile alg t g).2 ha.2.1
    refine ⟨?_, hb.2.1, extends_trans ha.1 hb.2.2⟩
    simp only [compileForest, List.map_cons, ha.2.2.2, hb.1]

def packing (bits : Nat) : Algebra Packed where
  leaf := DonorPackedTree.packLeafBits bits
  add := DonorPackedTree.packedAddBits bits
  sub := DonorPackedTree.packedSubBits bits
  mul := DonorPackedTree.packedMul

theorem fold_packing (bits : Nat) (t : Tree) :
    fold (packing bits) t = DonorPackedTree.packedBits bits t := by
  induction t <;> simp [fold, packing, DonorPackedTree.packedBits, *]

def packedForest (bits : Nat) (ts : List Tree) : List Packed × Graph Packed :=
  compileForest (packing bits) ts #[]

theorem packedForest_sound (bits : Nat) (ts : List Tree) :
    (packedForest bits ts).1 = ts.map (DonorPackedTree.packedBits bits) := by
  rw [packedForest, (compileForest_sound _ _ _ (empty_valid _)).1]
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [List.map_cons, fold_packing, ih]

/-- Replay the already constructed flat topology with a different
algebra. Values in the input graph are deliberately ignored. -/
def replayGraph (alg : Algebra α) (g : Graph β) : Graph α :=
  g.toList.foldl (fun acc c => acc.push ⟨c.key,evalNode alg acc c.key⟩) #[]

theorem replayGraph_push (alg : Algebra α) (g : Graph β) (c : Cell β) :
    replayGraph alg (g.push c) =
      (replayGraph alg g).push ⟨c.key,evalNode alg (replayGraph alg g) c.key⟩ := by
  simp [replayGraph, List.foldl_append]

private theorem fold_keys (alg : Algebra α) (ls : List (Cell β)) (acc : Graph α) :
    ((ls.foldl (fun a c => a.push ⟨c.key,evalNode alg a c.key⟩) acc).map
      Cell.key).toList = (acc.map Cell.key).toList ++ ls.map Cell.key := by
  induction ls generalizing acc with
  | nil => simp
  | cons c ls ih =>
    simp [List.foldl_cons, ih, Array.map_push, List.append_assoc]

theorem replayGraph_keys (alg : Algebra α) (g : Graph β) :
    (replayGraph alg g).map Cell.key = g.map Cell.key := by
  apply Array.toList_inj.mp
  simpa [replayGraph] using fold_keys alg g.toList (#[] : Graph α)

/-- The second pass needs only topology, not the potentially large
slice summaries. Drop metadata before evaluating packed integers. -/
def eraseValues (g : Graph β) : Graph Unit :=
  g.map (fun c => ⟨c.key,()⟩)

theorem replayGraph_eraseValues (alg : Algebra α) (g : Graph β) :
    replayGraph alg (eraseValues g) = replayGraph alg g := by
  simp only [replayGraph,eraseValues,Array.toList_map,List.foldl_map,Function.comp_def]

theorem replayGraph_size (alg : Algebra α) (g : Graph β) :
    (replayGraph alg g).size = g.size := by
  simpa only [Array.size_map] using congrArg Array.size (replayGraph_keys alg g)

theorem replayGraph_find (alg : Algebra α) (g : Graph β) (n : Node) :
    (replayGraph alg g).findIdx? (fun c => decide (c.key = n)) =
      g.findIdx? (fun c => decide (c.key = n)) := by
  have h := congrArg (fun ks : Array Node => ks.findIdx? (fun k => decide (k = n)))
    (replayGraph_keys alg g)
  simpa only [Array.findIdx?_map, Function.comp_def] using h

theorem intern_replay (alg : Algebra α) (meta : Algebra β)
    (g : Graph β) (n : Node) :
    intern alg (replayGraph alg g) n =
      ((intern meta g n).1, replayGraph alg (intern meta g n).2) := by
  unfold intern
  rw [replayGraph_find]
  split
  · rfl
  · simp only [replayGraph_size, replayGraph_push]

theorem compile_replay (alg : Algebra α) (meta : Algebra β)
    (t : Tree) (g : Graph β) :
    compile alg t (replayGraph alg g) =
      ((compile meta t g).1, replayGraph alg (compile meta t g).2) := by
  induction t generalizing g with
  | leaf p => exact intern_replay alg meta g (.leaf p)
  | add a b ha hb =>
    simp only [compile]
    rw [ha g]
    change intern alg (compile alg b (replayGraph alg (compile meta a g).2)).2
      (.add (compile meta a g).1 (compile alg b (replayGraph alg (compile meta a g).2)).1) = _
    rw [hb (compile meta a g).2]
    exact intern_replay alg meta _ _
  | sub a b ha hb =>
    simp only [compile]
    rw [ha g]
    change intern alg (compile alg b (replayGraph alg (compile meta a g).2)).2
      (.sub (compile meta a g).1 (compile alg b (replayGraph alg (compile meta a g).2)).1) = _
    rw [hb (compile meta a g).2]
    exact intern_replay alg meta _ _
  | mul a b ha hb =>
    simp only [compile]
    rw [ha g]
    change intern alg (compile alg b (replayGraph alg (compile meta a g).2)).2
      (.mul (compile meta a g).1 (compile alg b (replayGraph alg (compile meta a g).2)).1) = _
    rw [hb (compile meta a g).2]
    exact intern_replay alg meta _ _

def compileRoots (alg : Algebra α) : List Tree → Graph α → List Nat × Graph α
  | [], g => ([],g)
  | t::ts, g =>
    let a := compile alg t g
    let b := compileRoots alg ts a.2
    (a.1::b.1,b.2)

theorem compileRoots_sound (alg : Algebra α) (ts : List Tree)
    (g : Graph α) (hg : Valid alg g) :
    ((compileRoots alg ts g).1.map (read alg (compileRoots alg ts g).2) =
      ts.map (fold alg)) ∧ Valid alg (compileRoots alg ts g).2 ∧
        Extends g (compileRoots alg ts g).2 := by
  induction ts generalizing g with
  | nil => exact ⟨rfl,hg,extends_refl g⟩
  | cons t ts ih =>
    have ha := compile_sound alg t g hg
    have hb := ih (compile alg t g).2 ha.2.1
    refine ⟨?_,hb.2.1,extends_trans ha.1 hb.2.2⟩
    simp only [compileRoots,List.map_cons,hb.1]
    rw [read_ext alg hb.2.2 ha.2.2.1,ha.2.2.2]

theorem compileRoots_replay (alg : Algebra α) (meta : Algebra β)
    (ts : List Tree) (g : Graph β) :
    compileRoots alg ts (replayGraph alg g) =
      ((compileRoots meta ts g).1,replayGraph alg (compileRoots meta ts g).2) := by
  induction ts generalizing g with
  | nil => rfl
  | cons t ts ih =>
    simp only [compileRoots]
    rw [compile_replay alg meta t g]
    change ((compile meta t g).1 :: (compileRoots alg ts
      (replayGraph alg (compile meta t g).2)).1,
      (compileRoots alg ts (replayGraph alg (compile meta t g).2)).2) = _
    rw [ih (compile meta t g).2]

/-- The same node IDs are used for metadata and packed arithmetic.
The proof reduces to the generic interning invariant, not to an
untrusted comparison of the resulting integers. -/
theorem replayRoots_sound (alg : Algebra α) (meta : Algebra β) (ts : List Tree) :
    (compileRoots meta ts #[]).1.map
      (read alg (replayGraph alg (compileRoots meta ts #[]).2)) =
        ts.map (fold alg) := by
  have h := compileRoots_replay alg meta ts #[]
  change compileRoots alg ts #[] = _ at h
  have hs := (compileRoots_sound alg ts #[] (empty_valid alg)).1
  rw [h] at hs
  exact hs

end Brent.Paper2.Nonlinear.DonorPackedFlat
