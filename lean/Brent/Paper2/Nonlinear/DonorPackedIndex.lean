import Brent.Paper2.Nonlinear.DonorPackedFlat

/-! Bucket-indexed interning for both source and physical DAGs.
Buckets contain candidate node IDs, not numerical answers. Each hit
checks the full node against the actual append-only graph. Collisions
cannot change a computed value; even a missing or inaccurate index
can only cause duplicate nodes. The proofs assume no hash property
or index-completeness invariant. Fixed bucket count does not cap nodes. -/
namespace Brent.Paper2.Nonlinear.DonorPackedIndex
open Brent.Paper2.Archive
open DonorPackedTree (Tree)
open DonorPackedFlat (Node Cell Graph fold read evalNode)
set_option Elab.async false

def bucketCount : Nat := 4096

def bucket (n : Node) : Nat :=
  (match n with
   | .leaf p => DonorPackedDag.fingerprint (.leaf p)
   | .add a b => 65599*a+257*b+11
   | .sub a b => 65599*a+257*b+13
   | .mul a b => 65599*a+257*b+17) % bucketCount

structure State (α : Type) where
  graph : Graph α
  buckets : Array (List Nat)

def empty : State α := ⟨#[],Array.replicate bucketCount []⟩

def keyAt (g : Graph α) (i : Nat) : Option Node :=
  (g[i]?).map Cell.key

def scan (g : Graph α) (n : Node) : List Nat → Option Nat
  | [] => none
  | i::is => if keyAt g i = some n then some i else scan g n is

theorem scan_sound (g : Graph α) (n : Node) (ids : List Nat)
    (i : Nat) (h : scan g n ids = some i) : keyAt g i = some n := by
  induction ids with
  | nil => simp [scan] at h
  | cons j js ih =>
    by_cases hj : keyAt g j = some n
    · have he : j=i := by simpa [scan,hj] using h
      exact he ▸ hj
    · exact ih (by simpa [scan,hj] using h)

def lookup (s : State α) (n : Node) : Option Nat :=
  scan s.graph n (s.buckets.getD (bucket n) [])

def insert (alg : DonorPackedFlat.Algebra α) (s : State α) (n : Node) : State α :=
  ⟨s.graph.push ⟨n,evalNode alg s.graph n⟩,
    s.buckets.modify (bucket n) (fun ids => s.graph.size::ids)⟩

def intern (alg : DonorPackedFlat.Algebra α) (s : State α) (n : Node) :
    Nat × State α :=
  match lookup s n with
  | some i => (i,s)
  | none => (s.graph.size,insert alg s n)

def Result (alg : DonorPackedFlat.Algebra α) (s : State α) (v : α)
    (r : Nat × State α) : Prop :=
  DonorPackedFlat.Extends s.graph r.2.graph ∧
    DonorPackedFlat.Valid alg r.2.graph ∧
    r.1 < r.2.graph.size ∧ read alg r.2.graph r.1 = v

theorem intern_sound (alg : DonorPackedFlat.Algebra α) (s : State α) (n : Node)
    (hs : DonorPackedFlat.Valid alg s.graph) (hn : n.Good s.graph.size) :
    Result alg s (evalNode alg s.graph n) (intern alg s n) := by
  unfold intern
  split
  · rename_i i hi
    have hk := scan_sound s.graph n (s.buckets.getD (bucket n) []) i
      (show scan s.graph n (s.buckets.getD (bucket n) []) = some i from hi)
    cases he : s.graph[i]? with
    | none => simp [keyAt,he] at hk
    | some e =>
      have hkey : e.key=n := by simpa [keyAt,he] using hk
      have hv := (hs i e he).2
      obtain ⟨hlt, _⟩ := Array.getElem?_eq_some_iff.mp he
      refine ⟨DonorPackedFlat.extends_refl _,hs,hlt,?_⟩
      simpa only [read,he,Option.map_some,Option.getD_some,hv,hkey]
  · refine ⟨DonorPackedFlat.extends_push _ _,DonorPackedFlat.valid_push alg _ hs n hn,
      by simp [insert],?_⟩
    simp [insert,read,Array.getElem?_push]

def compile (alg : DonorPackedFlat.Algebra α) : Tree → State α → Nat × State α
  | .leaf p,s => intern alg s (.leaf p)
  | .add a b, s =>
    let ra := compile alg a s
    let rb := compile alg b ra.2
    intern alg rb.2 (.add ra.1 rb.1)
  | .sub a b, s =>
    let ra := compile alg a s
    let rb := compile alg b ra.2
    intern alg rb.2 (.sub ra.1 rb.1)
  | .mul a b, s =>
    let ra := compile alg a s
    let rb := compile alg b ra.2
    intern alg rb.2 (.mul ra.1 rb.1)

theorem compile_sound (alg : DonorPackedFlat.Algebra α) (t : Tree) (s : State α)
    (hs : DonorPackedFlat.Valid alg s.graph) :
    Result alg s (fold alg t) (compile alg t s) := by
  induction t generalizing s with
  | leaf p =>
    exact intern_sound alg s (.leaf p) hs (by simp [Node.Good,Node.children])
  | add a b ha hb =>
    let ra := compile alg a s
    let rb := compile alg b ra.2
    have hA := ha s hs
    have hB := hb ra.2 hA.2.1
    have hbound : ra.1 < rb.2.graph.size :=
      hA.2.2.1.trans_le (DonorPackedFlat.extends_size hB.1)
    have hN : Node.Good (.add ra.1 rb.1) rb.2.graph.size := by
      intro j hj
      simp [Node.children] at hj
      rcases hj with rfl | rfl
      · exact hbound
      · exact hB.2.2.1
    have hC := intern_sound alg rb.2 (.add ra.1 rb.1) hB.2.1 hN
    change Result alg s (fold alg (.add a b)) (intern alg rb.2 (.add ra.1 rb.1))
    refine ⟨DonorPackedFlat.extends_trans (DonorPackedFlat.extends_trans hA.1 hB.1) hC.1,
      hC.2.1,hC.2.2.1,?_⟩
    rw [hC.2.2.2]
    change alg.add (read alg rb.2.graph ra.1) (read alg rb.2.graph rb.1) =
      alg.add (fold alg a) (fold alg b)
    rw [DonorPackedFlat.read_ext alg hB.1 hA.2.2.1,hA.2.2.2,hB.2.2.2]
  | sub a b ha hb =>
    let ra := compile alg a s
    let rb := compile alg b ra.2
    have hA := ha s hs
    have hB := hb ra.2 hA.2.1
    have hbound : ra.1 < rb.2.graph.size :=
      hA.2.2.1.trans_le (DonorPackedFlat.extends_size hB.1)
    have hN : Node.Good (.sub ra.1 rb.1) rb.2.graph.size := by
      intro j hj
      simp [Node.children] at hj
      rcases hj with rfl | rfl
      · exact hbound
      · exact hB.2.2.1
    have hC := intern_sound alg rb.2 (.sub ra.1 rb.1) hB.2.1 hN
    change Result alg s (fold alg (.sub a b)) (intern alg rb.2 (.sub ra.1 rb.1))
    refine ⟨DonorPackedFlat.extends_trans (DonorPackedFlat.extends_trans hA.1 hB.1) hC.1,
      hC.2.1,hC.2.2.1,?_⟩
    rw [hC.2.2.2]
    change alg.sub (read alg rb.2.graph ra.1) (read alg rb.2.graph rb.1) =
      alg.sub (fold alg a) (fold alg b)
    rw [DonorPackedFlat.read_ext alg hB.1 hA.2.2.1,hA.2.2.2,hB.2.2.2]
  | mul a b ha hb =>
    let ra := compile alg a s
    let rb := compile alg b ra.2
    have hA := ha s hs
    have hB := hb ra.2 hA.2.1
    have hbound : ra.1 < rb.2.graph.size :=
      hA.2.2.1.trans_le (DonorPackedFlat.extends_size hB.1)
    have hN : Node.Good (.mul ra.1 rb.1) rb.2.graph.size := by
      intro j hj
      simp [Node.children] at hj
      rcases hj with rfl | rfl
      · exact hbound
      · exact hB.2.2.1
    have hC := intern_sound alg rb.2 (.mul ra.1 rb.1) hB.2.1 hN
    change Result alg s (fold alg (.mul a b)) (intern alg rb.2 (.mul ra.1 rb.1))
    refine ⟨DonorPackedFlat.extends_trans (DonorPackedFlat.extends_trans hA.1 hB.1) hC.1,
      hC.2.1,hC.2.2.1,?_⟩
    rw [hC.2.2.2]
    change alg.mul (read alg rb.2.graph ra.1) (read alg rb.2.graph rb.1) =
      alg.mul (fold alg a) (fold alg b)
    rw [DonorPackedFlat.read_ext alg hB.1 hA.2.2.1,hA.2.2.2,hB.2.2.2]

def replayState (alg : DonorPackedFlat.Algebra α) (s : State β) : State α :=
  ⟨DonorPackedFlat.replayGraph alg s.graph,s.buckets⟩

theorem keyAt_replay (alg : DonorPackedFlat.Algebra α) (s : State β) (i : Nat) :
    keyAt (replayState alg s).graph i = keyAt s.graph i := by
  have h := congrArg (fun g : Array Node => g[i]?)
    (DonorPackedFlat.replayGraph_keys alg s.graph)
  simpa only [keyAt,replayState,Array.getElem?_map] using h

theorem scan_replay (alg : DonorPackedFlat.Algebra α) (s : State β)
    (n : Node) (ids : List Nat) :
    scan (replayState alg s).graph n ids = scan s.graph n ids := by
  induction ids with
  | nil => rfl
  | cons i ids ih => simp only [scan,keyAt_replay,ih]

theorem lookup_replay (alg : DonorPackedFlat.Algebra α) (s : State β) (n : Node) :
    lookup (replayState alg s) n = lookup s n := by
  exact scan_replay alg s n _

theorem intern_replay (alg : DonorPackedFlat.Algebra α)
    (meta : DonorPackedFlat.Algebra β) (s : State β) (n : Node) :
    intern alg (replayState alg s) n =
      ((intern meta s n).1,replayState alg (intern meta s n).2) := by
  unfold intern
  rw [lookup_replay]
  split
  · rfl
  · simp only [insert,replayState,DonorPackedFlat.replayGraph_size,
      DonorPackedFlat.replayGraph_push]

theorem compile_replay (alg : DonorPackedFlat.Algebra α)
    (meta : DonorPackedFlat.Algebra β) (t : Tree) (s : State β) :
    compile alg t (replayState alg s) =
      ((compile meta t s).1,replayState alg (compile meta t s).2) := by
  induction t generalizing s with
  | leaf p => exact intern_replay alg meta s (.leaf p)
  | add a b ha hb =>
    simp only [compile]
    rw [ha s]
    change intern alg (compile alg b (replayState alg (compile meta a s).2)).2
      (.add (compile meta a s).1 (compile alg b
        (replayState alg (compile meta a s).2)).1) = _
    rw [hb (compile meta a s).2]
    exact intern_replay alg meta _ _
  | sub a b ha hb =>
    simp only [compile]
    rw [ha s]
    change intern alg (compile alg b (replayState alg (compile meta a s).2)).2
      (.sub (compile meta a s).1 (compile alg b
        (replayState alg (compile meta a s).2)).1) = _
    rw [hb (compile meta a s).2]
    exact intern_replay alg meta _ _
  | mul a b ha hb =>
    simp only [compile]
    rw [ha s]
    change intern alg (compile alg b (replayState alg (compile meta a s).2)).2
      (.mul (compile meta a s).1 (compile alg b
        (replayState alg (compile meta a s).2)).1) = _
    rw [hb (compile meta a s).2]
    exact intern_replay alg meta _ _

def compileRoots (alg : DonorPackedFlat.Algebra α) :
    List Tree → State α → List Nat × State α
  | [],s => ([],s)
  | t::ts,s =>
    let a := compile alg t s
    let b := compileRoots alg ts a.2
    (a.1::b.1,b.2)

theorem compileRoots_sound (alg : DonorPackedFlat.Algebra α)
    (ts : List Tree) (s : State α) (hs : DonorPackedFlat.Valid alg s.graph) :
    (compileRoots alg ts s).1.map (read alg (compileRoots alg ts s).2.graph) =
      ts.map (fold alg) ∧ DonorPackedFlat.Valid alg (compileRoots alg ts s).2.graph ∧
      DonorPackedFlat.Extends s.graph (compileRoots alg ts s).2.graph := by
  induction ts generalizing s with
  | nil => exact ⟨rfl,hs,DonorPackedFlat.extends_refl _⟩
  | cons t ts ih =>
    have ha := compile_sound alg t s hs
    have hb := ih (compile alg t s).2 ha.2.1
    refine ⟨?_,hb.2.1,DonorPackedFlat.extends_trans ha.1 hb.2.2⟩
    simp only [compileRoots,List.map_cons,hb.1]
    rw [DonorPackedFlat.read_ext alg hb.2.2 ha.2.2.1,ha.2.2.2]

theorem compileRoots_replay (alg : DonorPackedFlat.Algebra α)
    (meta : DonorPackedFlat.Algebra β) (ts : List Tree) (s : State β) :
    compileRoots alg ts (replayState alg s) =
      ((compileRoots meta ts s).1,replayState alg (compileRoots meta ts s).2) := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
    simp only [compileRoots]
    rw [compile_replay alg meta t s]
    change ((compile meta t s).1 :: (compileRoots alg ts
      (replayState alg (compile meta t s).2)).1,
      (compileRoots alg ts (replayState alg (compile meta t s).2)).2) = _
    rw [ih (compile meta t s).2]

def build (alg : DonorPackedFlat.Algebra α) (ts : List Tree) :
    List Nat × Graph α :=
  let r := compileRoots alg ts empty
  (r.1,r.2.graph)

theorem build_sound (alg : DonorPackedFlat.Algebra α) (ts : List Tree) :
    (build alg ts).1.map (read alg (build alg ts).2) = ts.map (fold alg) :=
  (compileRoots_sound alg ts empty (DonorPackedFlat.empty_valid alg)).1

theorem replayRoots_sound (alg : DonorPackedFlat.Algebra α)
    (meta : DonorPackedFlat.Algebra β) (ts : List Tree) :
    (build meta ts).1.map (read alg (DonorPackedFlat.replayGraph alg (build meta ts).2)) =
      ts.map (fold alg) := by
  have h := compileRoots_replay alg meta ts empty
  change compileRoots alg ts empty = _ at h
  have hs := (compileRoots_sound alg ts empty (DonorPackedFlat.empty_valid alg)).1
  rw [h] at hs
  exact hs

end Brent.Paper2.Nonlinear.DonorPackedIndex
