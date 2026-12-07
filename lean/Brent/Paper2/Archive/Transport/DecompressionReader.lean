import Brent.Paper2.Archive.Transport.DecompressionEvaluation
import Brent.Paper2.Archive.BoundedIteration

/-! Input-reader presentation of the original reversed decompressor.
The source-array decoder is recovered definitionally at every step. This
allows certified bounded block access without changing decompression rules. -/

namespace Brent.Paper2.Archive.ActualTransport.DecompressionReader

private def literalStep (readByte : Nat → Nat) (s : List Nat × Nat) (_ : Nat) :
    List Nat × Nat := (readByte s.2 :: s.1, s.2 + 1)

private def literal (readByte : Nat → Nat) (n : Nat) (s : List Nat × Nat) :
    List Nat × Nat := (List.range n).foldl (literalStep readByte) s

private def referenceStep (distance : Nat) (out : List Nat) (_ : Nat) : List Nat :=
  ByteAccumulator.reverseLookup out distance 0 :: out

private def reference (distance n : Nat) (out : List Nat) : List Nat :=
  (List.range n).foldl (referenceStep distance) out

def step (inputSize : Nat) (readByte : Nat → Nat) (_ : Nat) (s : List Nat × Nat) :
    Id (ForInStep (List Nat × Nat)) :=
  if s.2 ≥ inputSize then .done s
  else
    let tag := readByte s.2
    let i := s.2 + 1
    if tag < 128 then .yield (literal readByte tag (s.1, i))
    else
      let distance := 256 * readByte i + readByte (i + 1)
      .yield (reference distance (tag - 128 + 4) s.1, i + 2)

def output (inputSize : Nat) (readByte : Nat → Nat) : Array Nat :=
  (forIn (m := Id) (List.range inputSize) ([],0) (step inputSize readByte)).1.reverse.toArray

theorem step_original (a : Array Nat) (j : Nat) (s : List Nat × Nat) :
    step a.size (fun i => a.getD i 0) j s =
      DecompressionEvaluation.reverseStep a j s := rfl

theorem output_original (a : Array Nat) :
    output a.size (fun i => a.getD i 0) = decompress a :=
  (DecompressionEvaluation.decompress_eq_reverse a).symm

def outputBounded (inputSize : Nat) (readByte : Nat → Nat) : Array Nat :=
  (BoundedIteration.run (step inputSize readByte 0) inputSize ([],0)).1.reverse.toArray

theorem output_eq_bounded (inputSize : Nat) (readByte : Nat → Nat) :
    output inputSize readByte = outputBounded inputSize readByte :=
  congrArg (fun s : List Nat × Nat => s.1.reverse.toArray)
    (BoundedIteration.forIn_range_eq_run (step inputSize readByte 0) inputSize ([],0))

theorem outputBounded_original (a : Array Nat) :
    outputBounded a.size (fun i => a.getD i 0) = decompress a :=
  (output_eq_bounded a.size (fun i => a.getD i 0)).symm.trans (output_original a)

theorem step_done_fixed (inputSize : Nat) (readByte : Nat → Nat)
    (s t : List Nat × Nat) (h : step inputSize readByte 0 s = .done t) :
    step inputSize readByte 0 t = .done t := by
  by_cases hs : s.2 ≥ inputSize
  · have hsource : step inputSize readByte 0 s = .done s := by
      unfold step
      exact if_pos hs
    have ht : s = t := congrArg
      (fun v : ForInStep (List Nat × Nat) =>
        match v with | .done u => u | .yield u => u) (hsource.symm.trans h)
    subst t
    exact hsource
  · by_cases ht : readByte s.2 < 128 <;> simp [step, hs, ht] at h

theorem outputBounded_of_run (inputSize : Nat) (readByte : Nat → Nat)
    (s : List Nat × Nat)
    (h : BoundedIteration.run (step inputSize readByte 0) inputSize ([],0) = s) :
    outputBounded inputSize readByte = s.1.reverse.toArray :=
  congrArg (fun t : List Nat × Nat => t.1.reverse.toArray) h

theorem output_of_run (inputSize : Nat) (readByte : Nat → Nat)
    (s : List Nat × Nat)
    (h : BoundedIteration.run (step inputSize readByte 0) inputSize ([],0) = s) :
    output inputSize readByte = s.1.reverse.toArray :=
  (output_eq_bounded inputSize readByte).trans (outputBounded_of_run inputSize readByte s h)

end Brent.Paper2.Archive.ActualTransport.DecompressionReader
