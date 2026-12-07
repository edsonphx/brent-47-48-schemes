import Init

/-! Exact accumulator identities for stream decoding.  These statements
cover every input, including empty output and out-of-range references. -/
namespace Brent.Paper2.Archive.ByteAccumulator

universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}

def mapStep (f : α → β) : ForInStep α → ForInStep β
  | .done a => .done (f a)
  | .yield a => .yield (f a)

theorem forIn_state_map (f : α → β)
    (step : γ → α → Id (ForInStep α))
    (step' : γ → β → Id (ForInStep β))
    (hstep : ∀ c a, step' c (f a) = mapStep f (step c a))
    (xs : List γ) (a : α) :
    f (forIn xs a step) = forIn xs (f a) step' := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forIn_cons, hstep]
    cases hs : step x a with
    | done a' => rfl
    | yield a' => simpa [hs, mapStep] using ih a'

def saturatedGetD : List α → Nat → α → α
  | [], _, fallback => fallback
  | [x], _, _ => x
  | x::y::xs, 0, _ => x
  | _::y::xs, i+1, fallback => saturatedGetD (y::xs) i fallback

theorem saturatedGetD_eq (xs : List α) (i : Nat) (fallback : α) :
    saturatedGetD xs i fallback =
      xs.getD (min (i+1) xs.length - 1) fallback := by
  induction xs generalizing i with
  | nil => simp [saturatedGetD]
  | cons x xs ih =>
    cases xs with
    | nil => simp [saturatedGetD]
    | cons y ys =>
      cases i with
      | zero => simp [saturatedGetD]
      | succ i =>
        have he : min (i+1+1) ((x::y::ys).length) - 1 =
            (min (i+1) ((y::ys).length) - 1) + 1 := by
          simp only [List.length_cons]
          omega
        rw [saturatedGetD, ih, he]
        rfl

def reverseLookup (xs : List α) (distance : Nat) (fallback : α) : α :=
  match distance with
  | 0 => fallback
  | d+1 => saturatedGetD xs d fallback

theorem reverseLookup_eq (xs : List α) (distance : Nat) (fallback : α) :
    reverseLookup xs distance fallback =
      xs.reverse.getD (xs.length-distance) fallback := by
  cases distance with
  | zero =>
    simp [reverseLookup, List.getD_eq_getElem?_getD]
  | succ d =>
    by_cases hx : xs=[]
    · subst xs
      simp [reverseLookup, saturatedGetD]
    · have hn : 0 < xs.length := List.length_pos_iff.mpr hx
      rw [reverseLookup, saturatedGetD_eq]
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_reverse (l := xs) (i := xs.length-(d+1)) (by omega)]
      have hi : min (d+1) xs.length - 1 = xs.length - 1 - (xs.length-(d+1)) := by
        omega
      exact congrArg (fun i : Nat => (xs[i]?).getD fallback) hi

end Brent.Paper2.Archive.ByteAccumulator
