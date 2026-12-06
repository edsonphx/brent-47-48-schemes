import Brent.Paper2.Archive.Transport.DecoderCore

/-! Evaluation of the original base64 decoder with a reversed list accumulator.
The equality holds for every string, including padding and non-alphabet input.
The original decoder definition is retained without modification. -/

namespace Brent.Paper2.Archive.ActualTransport

namespace Base64Evaluation

private abbrev ArrayState := MProd (Array Nat) (MProd Nat Nat)

private def forwardStep (a : ArrayState) (c : Char) : ArrayState :=
  if c != '=' then
    let x := 64*a.2.2+digit64 c.toNat
    let n := a.2.1+6
    if n≥8 then
      let n := n-8
      ⟨a.1.push (x / 2^n), n, x % 2^n⟩
    else ⟨a.1,n,x⟩
  else a

def reverseStep (a : List Nat × Nat × Nat) (c : Char) :
    List Nat × Nat × Nat :=
  if c != '=' then
    let x := 64*a.2.2+digit64 c.toNat
    let n := a.2.1+6
    if n≥8 then
      let n := n-8
      ((x / 2^n)::a.1, n, x % 2^n)
    else (a.1,n,x)
  else a

private def forwardState (a : List Nat × Nat × Nat) : ArrayState :=
  ⟨a.1.reverse.toArray,a.2.1,a.2.2⟩

private theorem step_eq (a : List Nat × Nat × Nat) (c : Char) :
    forwardStep (forwardState a) c = forwardState (reverseStep a c) := by
  cases a with
  | mk xs nx =>
    cases nx with
    | mk n x =>
      by_cases hc : c != '='
      · by_cases hn : n+6≥8
        · simp [forwardStep,reverseStep,forwardState,hc,hn,List.reverse_cons]
        · simp [forwardStep,reverseStep,forwardState,hc,hn]
      · simp [forwardStep,reverseStep,forwardState,hc]

private def loopStep (c : Char) (a : ArrayState) : Id (ForInStep ArrayState) :=
  if c != '=' then
    let x := 64*a.2.2+digit64 c.toNat
    let n := a.2.1+6
    if n≥8 then
      let n := n-8
      pure (.yield ⟨a.1.push (x / 2^n), n, x % 2^n⟩)
    else pure (.yield ⟨a.1,n,x⟩)
  else pure (.yield a)

private theorem loopStep_eq (c : Char) (a : ArrayState) :
    loopStep c a = pure (ForInStep.yield (forwardStep a c)) := by
  by_cases hc : c != '='
  · by_cases hn : a.2.1+6≥8
    · simp [loopStep,forwardStep,hc,hn]
    · simp [loopStep,forwardStep,hc,hn]
  · simp [loopStep,forwardStep,hc]

private theorem forward_eq_fold (s : String) :
    decode64 s = (s.toList.foldl forwardStep (⟨#[],0,0⟩ : ArrayState)).1 := by
  change (match forIn (m := Id) s.toList (⟨#[],0,0⟩ : ArrayState) loopStep with
    | ⟨a, _, _⟩ => a) = _
  have hs : loopStep = fun c a => pure (ForInStep.yield (forwardStep a c)) := by
    funext c a
    exact loopStep_eq c a
  rw [hs, List.forIn_pure_yield_eq_foldl]

def decodeChars (chars : List Char) : Array Nat :=
  (chars.foldl reverseStep ([],0,0)).1.reverse.toArray

theorem decode64_eq_chars (s : String) : decode64 s = decodeChars s.toList := by
  have h := List.foldl_hom forwardState (l := s.toList) (init := ([],0,0)) step_eq
  have hfst := congrArg MProd.fst h
  rw [forward_eq_fold]
  exact hfst

end Base64Evaluation

end Brent.Paper2.Archive.ActualTransport
