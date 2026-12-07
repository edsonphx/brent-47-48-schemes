import Brent.Paper2.Archive.ChunkedByteBuffer
import Brent.Paper2.Archive.Transport.DecompressionByteAccess

/-! A certified bounded-block evaluator for the unchanged transport decoder.
Only its accumulator representation changes; flattening recovers every step
of the original reader, including saturated out-of-range references. -/
namespace Brent.Paper2.Archive.ActualTransport.ChunkedDecompression

open ChunkedByteBuffer ByteAccumulator

abbrev State := Buffer × Nat

def toListState (s : State) : List Nat × Nat := (s.1.toList, s.2)

private def literalStep (readByte : Nat → Nat) (s : State) (_ : Nat) : State :=
  (push s.1 (readByte s.2), s.2 + 1)

private def literal (readByte : Nat → Nat) (n : Nat) (s : State) : State :=
  (List.range n).foldl (literalStep readByte) s

private def referenceStep (distance : Nat) (b : Buffer) (_ : Nat) : Buffer :=
  push b (backward b distance 0)

private def reference (distance n : Nat) (b : Buffer) : Buffer :=
  (List.range n).foldl (referenceStep distance) b

private theorem literal_transport (readByte : Nat → Nat) (n : Nat) (s : State) :
    (List.range n).foldl (fun t : List Nat × Nat => fun _ =>
      (readByte t.2 :: t.1, t.2 + 1)) (toListState s) =
      toListState (literal readByte n s) := by
  apply List.foldl_hom toListState
  intro t j
  simp only [toListState, literalStep, push_toList]

private theorem reference_transport (distance n : Nat) (b : Buffer) :
    (List.range n).foldl (fun xs : List Nat => fun _ =>
      reverseLookup xs distance 0 :: xs) b.toList =
      (reference distance n b).toList := by
  apply List.foldl_hom Buffer.toList
  intro b j
  simp only [referenceStep, push_toList, backward_eq]

def step (inputSize : Nat) (readByte : Nat → Nat) (s : State) : ForInStep State :=
  if s.2 ≥ inputSize then .done s
  else
    let tag := readByte s.2
    let i := s.2 + 1
    if tag < 128 then .yield (literal readByte tag (s.1, i))
    else
      let distance := 256 * readByte i + readByte (i + 1)
      .yield (reference distance (tag - 128 + 4) s.1, i + 2)

theorem step_transport (inputSize : Nat) (readByte : Nat → Nat) (s : State) :
    DecompressionReader.step inputSize readByte 0 (toListState s) =
      mapStep toListState (step inputSize readByte s) := by
  cases s with
  | mk b i =>
    by_cases hstop : i ≥ inputSize
    · simp [step, DecompressionReader.step, toListState, hstop, mapStep]
    · by_cases htag : readByte i < 128
      · simpa only [step, DecompressionReader.step, toListState,
          if_neg hstop, if_pos htag, mapStep] using
          congrArg ForInStep.yield (literal_transport readByte (readByte i) (b,i+1))
      · simpa only [step, DecompressionReader.step, toListState,
          if_neg hstop, if_neg htag, mapStep] using
          congrArg (fun xs : List Nat => ForInStep.yield (xs, i+1+2))
            (reference_transport (256 * readByte (i+1) + readByte (i+1+1))
              (readByte i - 128 + 4) b)

theorem run_transport (inputSize : Nat) (readByte : Nat → Nat) (fuel : Nat) (s : State) :
    toListState (BoundedIteration.run (step inputSize readByte) fuel s) =
      BoundedIteration.run (DecompressionReader.step inputSize readByte 0)
        fuel (toListState s) := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    simp only [BoundedIteration.run, step_transport]
    cases hs : step inputSize readByte s with
    | done t => rfl
    | yield t => simpa [hs, mapStep] using ih t

theorem step_done_fixed (inputSize : Nat) (readByte : Nat → Nat)
    (s t : State) (h : step inputSize readByte s = .done t) :
    step inputSize readByte t = .done t := by
  by_cases hs : s.2 ≥ inputSize
  · have hsource : step inputSize readByte s = .done s := by
      unfold step
      exact if_pos hs
    have ht : s = t := congrArg
      (fun v : ForInStep State => match v with | .done u => u | .yield u => u)
      (hsource.symm.trans h)
    subst t
    exact hsource
  · by_cases ht : readByte s.2 < 128 <;> simp [step, hs, ht] at h

theorem output_of_run (inputSize : Nat) (readByte : Nat → Nat) (s : State)
    (h : BoundedIteration.run (step inputSize readByte) inputSize (empty,0) = s) :
    DecompressionReader.outputBounded inputSize readByte = s.1.toList.reverse.toArray :=
  DecompressionReader.outputBounded_of_run inputSize readByte (toListState s)
    ((run_transport inputSize readByte inputSize (empty,0)).symm.trans
      (congrArg toListState h))

theorem raw_of_run (s : State)
    (h : BoundedIteration.run (step 12263 ByteCertificate.blockRead) 12263 (empty,0) = s) :
    raw = s.1.toList.reverse.toArray :=
  DecompressionReader.raw_eq_bounded_output.trans (output_of_run 12263 ByteCertificate.blockRead s h)

end Brent.Paper2.Archive.ActualTransport.ChunkedDecompression
