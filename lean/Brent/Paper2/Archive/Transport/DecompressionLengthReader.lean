import Brent.Paper2.Archive.Transport.DecompressionSize
import Brent.Paper2.Archive.BoundedIteration

/-! The original decompression-length projection with a certified byte reader.
The parameters change only evaluation strategy; exact size and pointwise byte
access suffice to identify it with the original array program. -/
namespace Brent.Paper2.Archive.ActualTransport.DecompressionSize

def readerStep (size : Nat) (read : Nat → Nat) (_ : Nat) (s : Nat × Nat) :
    Id (ForInStep (Nat × Nat)) :=
  if s.2 ≥ size then .done s
  else
    let tag := read s.2
    if tag < 128 then .yield (s.1 + tag, s.2 + 1 + tag)
    else .yield (s.1 + (tag - 128 + 4), s.2 + 3)

theorem sizeStep_eq_reader (a : Array Nat) (size : Nat) (read : Nat → Nat)
    (hsize : a.size = size) (hread : ∀ i, a.getD i 0 = read i) :
    sizeStep a = readerStep size read := by
  funext j s
  simp only [sizeStep, readerStep, hsize, hread]

def readerLength (size : Nat) (read : Nat → Nat) : Nat :=
  (BoundedIteration.run (fun s => readerStep size read 0 s) size (0, 0)).1

theorem decodedLength_eq_reader (a : Array Nat) (size : Nat) (read : Nat → Nat)
    (hsize : a.size = size) (hread : ∀ i, a.getD i 0 = read i) :
    decodedLength a = readerLength size read := by
  unfold decodedLength readerLength
  rw [hsize, sizeStep_eq_reader a size read hsize hread]
  exact congrArg Prod.fst
    (BoundedIteration.forIn_range_eq_run (fun s => readerStep size read 0 s) size (0, 0))

theorem readerLength_of_run (size : Nat) (read : Nat → Nat) (length index : Nat)
    (h : BoundedIteration.run (fun s => readerStep size read 0 s) size (0, 0) =
      (length, index)) : readerLength size read = length :=
  congrArg Prod.fst h

end Brent.Paper2.Archive.ActualTransport.DecompressionSize
