import Brent.Paper2.Archive.ByteAccumulator

/-! A byte buffer with certified block lengths. Flattening and backward
lookup agree with the original list accumulator for every distance. -/
namespace Brent.Paper2.Archive.ChunkedByteBuffer

structure Block where
  size : Nat
  data : List Nat
  size_eq : data.length = size
  deriving DecidableEq

def flatten : List Block → List Nat
  | [] => []
  | b :: bs => b.data ++ flatten bs

def total : List Block → Nat
  | [] => 0
  | b :: bs => b.size + total bs

theorem flatten_length (bs : List Block) : (flatten bs).length = total bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [flatten, total, List.length_append, b.size_eq, ih]

def read : List Block → Nat → Nat → Nat
  | [], _, fallback => fallback
  | b :: bs, i, fallback =>
      if i < b.size then b.data.getD i fallback else read bs (i - b.size) fallback

private theorem getD_append (xs ys : List Nat) (i fallback : Nat) :
    (xs ++ ys).getD i fallback =
      if i < xs.length then xs.getD i fallback else ys.getD (i - xs.length) fallback := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split <;> rfl

theorem read_eq (bs : List Block) (i fallback : Nat) :
    read bs i fallback = (flatten bs).getD i fallback := by
  induction bs generalizing i with
  | nil => rfl
  | cons b bs ih =>
      simp only [read, flatten, getD_append, b.size_eq, ih]

def pushBlocks (bs : List Block) (x : Nat) : List Block :=
  match bs with
  | [] => [⟨1, [x], rfl⟩]
  | b :: rest =>
      if b.size < 64 then
        ⟨b.size + 1, x :: b.data, by simp only [List.length_cons, b.size_eq]⟩ :: rest
      else ⟨1, [x], rfl⟩ :: b :: rest

theorem pushBlocks_flatten (bs : List Block) (x : Nat) :
    flatten (pushBlocks bs x) = x :: flatten bs := by
  cases bs with
  | nil => rfl
  | cons b rest =>
      by_cases h : b.size < 64 <;> simp [pushBlocks, h, flatten]

theorem pushBlocks_total (bs : List Block) (x : Nat) :
    total (pushBlocks bs x) = total bs + 1 := by
  cases bs with
  | nil => rfl
  | cons b rest =>
      by_cases h : b.size < 64 <;>
        simp [pushBlocks, h, total, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

structure Buffer where
  size : Nat
  blocks : List Block
  size_eq : total blocks = size
  deriving DecidableEq

def Buffer.toList (b : Buffer) : List Nat := flatten b.blocks

def empty : Buffer := ⟨0, [], rfl⟩

def push (b : Buffer) (x : Nat) : Buffer :=
  ⟨b.size + 1, pushBlocks b.blocks x, (pushBlocks_total b.blocks x).trans
    (congrArg (fun n => n + 1) b.size_eq)⟩

theorem push_toList (b : Buffer) (x : Nat) :
    (push b x).toList = x :: b.toList := pushBlocks_flatten b.blocks x

theorem toList_length (b : Buffer) : b.toList.length = b.size :=
  (flatten_length b.blocks).trans b.size_eq

def backward (b : Buffer) (distance fallback : Nat) : Nat :=
  match distance with
  | 0 => fallback
  | d + 1 => read b.blocks (min (d + 1) b.size - 1) fallback

theorem backward_eq (b : Buffer) (distance fallback : Nat) :
    backward b distance fallback = ByteAccumulator.reverseLookup b.toList distance fallback := by
  cases distance with
  | zero => rfl
  | succ d =>
      simp only [backward, ByteAccumulator.reverseLookup, ByteAccumulator.saturatedGetD_eq,
        read_eq, ← toList_length b]
      rfl

/-- Prepend a certified block with an explicit cached total. -/
def prependSized (head : Block) (tail : Buffer) (size : Nat)
    (h : head.size + tail.size = size) : Buffer :=
  ⟨size, head :: tail.blocks,
    (congrArg (fun n => head.size + n) tail.size_eq).trans h⟩

/-- The first `count` chronological bytes of a reversed block. -/
def prefixBlock (b : Block) (count : Nat) : Block :=
  ⟨min count b.size, b.data.drop (b.size - count), by
    rw [List.length_drop, b.size_eq]
    omega⟩

end Brent.Paper2.Archive.ChunkedByteBuffer
