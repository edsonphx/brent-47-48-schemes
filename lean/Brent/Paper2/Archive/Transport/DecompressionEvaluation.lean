import Brent.Paper2.Archive.Transport.DecompressionCore
import Brent.Paper2.Archive.ByteAccumulator

/-! Exact reversed-accumulator evaluation of the original bounded LZ decoder.
The theorem retains every input case, including out-of-range references. -/

namespace Brent.Paper2.Archive.ActualTransport
open ByteAccumulator

namespace DecompressionEvaluation

private abbrev ArrayState := MProd Nat (Array Nat)

private def toForward (s : List Nat × Nat) : ArrayState :=
  ⟨s.2,s.1.reverse.toArray⟩

private def literalForwardStep (a : Array Nat) (s : ArrayState) (_ : Nat) :
    ArrayState := ⟨s.1+1,s.2.push (a.getD s.1 0)⟩

private def literalReverseStep (a : Array Nat) (s : List Nat × Nat) (_ : Nat) :
    List Nat × Nat := (a.getD s.2 0 :: s.1,s.2+1)

private def literalForward (a : Array Nat) (n : Nat) (s : ArrayState) :
    ArrayState := (List.range n).foldl (literalForwardStep a) s

private def literalReverse (a : Array Nat) (n : Nat) (s : List Nat × Nat) :
    List Nat × Nat := (List.range n).foldl (literalReverseStep a) s

private theorem literal_transport (a : Array Nat) (n : Nat) (s : List Nat × Nat) :
    literalForward a n (toForward s) = toForward (literalReverse a n s) := by
  apply List.foldl_hom toForward
  intro s j
  cases s with
  | mk xs i =>
    simp [toForward,literalForwardStep,literalReverseStep,List.reverse_cons]

private theorem reverse_reference (xs : List Nat) (distance : Nat) :
    xs.reverse.toArray.getD (xs.reverse.toArray.size-distance) 0 =
      reverseLookup xs distance 0 := by
  rw [reverseLookup_eq]
  simp only [List.size_toArray,List.length_reverse,
    Array.getD_eq_getD_getElem?,List.getD_eq_getElem?_getD,List.getElem?_toArray]

private def referenceForwardStep (distance : Nat) (out : Array Nat) (_ : Nat) : Array Nat :=
  out.push (out.getD (out.size-distance) 0)

private def referenceReverseStep (distance : Nat) (out : List Nat) (_ : Nat) : List Nat :=
  reverseLookup out distance 0 :: out

private def referenceForward (distance n : Nat) (out : Array Nat) : Array Nat :=
  (List.range n).foldl (referenceForwardStep distance) out

private def referenceReverse (distance n : Nat) (out : List Nat) : List Nat :=
  (List.range n).foldl (referenceReverseStep distance) out

private theorem reference_transport (distance n : Nat) (out : List Nat) :
    referenceForward distance n out.reverse.toArray =
      (referenceReverse distance n out).reverse.toArray := by
  apply List.foldl_hom (fun xs : List Nat => xs.reverse.toArray)
  intro xs j
  simp only [referenceForwardStep,referenceReverseStep]
  rw [reverse_reference]
  simp [List.reverse_cons]

private def forwardStep (a : Array Nat) (_ : Nat) (s : ArrayState) :
    Id (ForInStep ArrayState) :=
  if s.1≥a.size then .done s
  else
    let tag := a.getD s.1 0
    let i := s.1+1
    if tag<128 then .yield (literalForward a tag ⟨i,s.2⟩)
    else
      let distance := 256*a.getD i 0+a.getD (i+1) 0
      .yield ⟨i+2,referenceForward distance (tag-128+4) s.2⟩

def reverseStep (a : Array Nat) (_ : Nat) (s : List Nat × Nat) :
    Id (ForInStep (List Nat × Nat)) :=
  if s.2≥a.size then .done s
  else
    let tag := a.getD s.2 0
    let i := s.2+1
    if tag<128 then .yield (literalReverse a tag (s.1,i))
    else
      let distance := 256*a.getD i 0+a.getD (i+1) 0
      .yield (referenceReverse distance (tag-128+4) s.1,i+2)

private theorem step_transport (a : Array Nat) (j : Nat) (s : List Nat × Nat) :
    forwardStep a j (toForward s) = mapStep toForward (reverseStep a j s) := by
  cases s with
  | mk xs i =>
    by_cases hstop : i≥a.size
    · simp [forwardStep,reverseStep,toForward,hstop,mapStep]
    · by_cases htag : a.getD i 0 < 128
      · simpa only [forwardStep,reverseStep,toForward,if_neg hstop,if_pos htag,
          mapStep] using congrArg ForInStep.yield
            (literal_transport a (a.getD i 0) (xs,i+1))
      · simpa only [forwardStep,reverseStep,toForward,if_neg hstop,if_neg htag,
          mapStep] using congrArg
            (fun out : Array Nat => ForInStep.yield (⟨i+1+2,out⟩ : ArrayState))
            (reference_transport (256*a.getD (i+1) 0+a.getD (i+1+1) 0)
              (a.getD i 0-128+4) xs)

private def sourceStep (a : Array Nat) (_ : Nat) (s : ArrayState) :
    Id (ForInStep ArrayState) :=
  if s.1≥a.size then .done s
  else
    let tag := a.getD s.1 0
    let i := s.1+1
    if tag<128 then
      let r := forIn (m := Id) (List.range tag) (⟨i,s.2⟩ : ArrayState)
        (fun _ r => pure (.yield ⟨r.1+1,r.2.push (a.getD r.1 0)⟩))
      .yield r
    else
      let distance := 256*a.getD i 0+a.getD (i+1) 0
      let out := forIn (m := Id) (List.range (tag-128+4)) s.2
        (fun _ out => pure (.yield (out.push (out.getD (out.size-distance) 0))))
      .yield ⟨i+2,out⟩

private theorem sourceStep_eq (a : Array Nat) (j : Nat) (s : ArrayState) :
    sourceStep a j s = forwardStep a j s := by
  cases s with
  | mk i out =>
    by_cases hstop : i≥a.size
    · simp only [sourceStep,forwardStep,if_pos hstop]
    · by_cases htag : a.getD i 0 < 128
      · simp only [sourceStep,forwardStep,if_neg hstop,if_pos htag,
          List.forIn_pure_yield_eq_foldl,literalForward,literalForwardStep]
        all_goals rfl
      · simp only [sourceStep,forwardStep,if_neg hstop,if_neg htag,
          List.forIn_pure_yield_eq_foldl,referenceForward,referenceForwardStep]
        all_goals rfl

private theorem forward_eq_loop (a : Array Nat) :
    decompress a =
      (forIn (m := Id) (List.range a.size) (⟨0,#[]⟩ : ArrayState) (forwardStep a)).2 := by
  change (forIn (m := Id) (List.range a.size) (⟨0,#[]⟩ : ArrayState) (sourceStep a)).2 = _
  have hs : sourceStep a = forwardStep a := by
    funext j s
    exact sourceStep_eq a j s
  rw [hs]

def decompressReverse (a : Array Nat) : Array Nat :=
  (forIn (m := Id) (List.range a.size) ([],0) (reverseStep a)).1.reverse.toArray

theorem decompress_eq_reverse (a : Array Nat) : decompress a = decompressReverse a := by
  have h := forIn_state_map toForward (reverseStep a) (forwardStep a)
    (step_transport a) (List.range a.size) ([],0)
  rw [forward_eq_loop]
  exact (congrArg MProd.snd h).symm

end DecompressionEvaluation
end Brent.Paper2.Archive.ActualTransport
