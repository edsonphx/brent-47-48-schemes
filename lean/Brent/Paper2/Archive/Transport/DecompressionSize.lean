import Brent.Paper2.Archive.Transport.DecompressionEvaluation

/-! The length of the original bounded decompressor can be evaluated using
only the input index and output length. The proof covers every input array,
including malformed references, and never evaluates reference output bytes. -/

namespace Brent.Paper2.Archive.ActualTransport.DecompressionSize
open ByteAccumulator DecompressionEvaluation

private def lengthState (s : List Nat × Nat) : Nat × Nat := (s.1.length, s.2)

private theorem literal_fold_state (a : Array Nat) (steps : List Nat)
    (xs : List Nat) (i : Nat) :
    lengthState (steps.foldl (fun (s : List Nat × Nat) _ =>
      (a.getD s.2 0 :: s.1, s.2 + 1)) (xs, i)) =
      (xs.length + steps.length, i + steps.length) := by
  induction steps generalizing xs i with
  | nil => simp [lengthState]
  | cons j steps ih =>
    simpa only [List.foldl_cons, List.length_cons, Nat.add_assoc,
      Nat.add_comm, Nat.add_left_comm] using ih (a.getD i 0 :: xs) (i + 1)

private theorem reference_fold_length (distance : Nat) (steps : List Nat)
    (xs : List Nat) :
    (steps.foldl (fun out _ => reverseLookup out distance 0 :: out) xs).length =
      xs.length + steps.length := by
  induction steps generalizing xs with
  | nil => simp
  | cons j steps ih =>
    simpa only [List.foldl_cons, List.length_cons, Nat.add_assoc,
      Nat.add_comm, Nat.add_left_comm] using ih (reverseLookup xs distance 0 :: xs)

def sizeStep (a : Array Nat) (_ : Nat) (s : Nat × Nat) :
    Id (ForInStep (Nat × Nat)) :=
  if s.2 ≥ a.size then .done s
  else
    let tag := a.getD s.2 0
    if tag < 128 then .yield (s.1 + tag, s.2 + 1 + tag)
    else .yield (s.1 + (tag - 128 + 4), s.2 + 3)

theorem step_length (a : Array Nat) (j : Nat) (s : List Nat × Nat) :
    sizeStep a j (lengthState s) =
      mapStep lengthState (DecompressionEvaluation.reverseStep a j s) := by
  cases s with
  | mk xs i =>
    by_cases hstop : i ≥ a.size
    · simp only [sizeStep, DecompressionEvaluation.reverseStep,
        lengthState, if_pos hstop, mapStep]
    · by_cases htag : a.getD i 0 < 128
      · simp only [sizeStep, DecompressionEvaluation.reverseStep,
          lengthState, if_neg hstop, if_pos htag, mapStep]
        apply congrArg ForInStep.yield
        change (xs.length + a.getD i 0, i + 1 + a.getD i 0) =
          lengthState ((List.range (a.getD i 0)).foldl
            (fun (s : List Nat × Nat) _ => (a.getD s.2 0 :: s.1, s.2 + 1)) (xs, i + 1))
        simpa only [List.length_range] using
          (literal_fold_state a (List.range (a.getD i 0)) xs (i + 1)).symm
      · simp only [sizeStep, DecompressionEvaluation.reverseStep,
          lengthState, if_neg hstop, if_neg htag, mapStep]
        apply congrArg ForInStep.yield
        change (xs.length + (a.getD i 0 - 128 + 4), i + 3) =
          (((List.range (a.getD i 0 - 128 + 4)).foldl
            (fun out _ => reverseLookup out
              (256 * a.getD (i + 1) 0 + a.getD (i + 1 + 1) 0) 0 :: out) xs).length,
            i + 1 + 2)
        have h := reference_fold_length
          (256 * a.getD (i + 1) 0 + a.getD (i + 1 + 1) 0)
          (List.range (a.getD i 0 - 128 + 4)) xs
        simp only [List.length_range] at h
        rw [h]

def decodedLength (a : Array Nat) : Nat :=
  (forIn (m := Id) (List.range a.size) (0, 0) (sizeStep a)).1

theorem decompress_size (a : Array Nat) : (decompress a).size = decodedLength a := by
  have h := forIn_state_map lengthState
    (DecompressionEvaluation.reverseStep a) (sizeStep a)
    (step_length a) (List.range a.size) ([], 0)
  rw [decompress_eq_reverse]
  simp only [decompressReverse, List.size_toArray, List.length_reverse, decodedLength]
  exact congrArg Prod.fst h

end Brent.Paper2.Archive.ActualTransport.DecompressionSize
