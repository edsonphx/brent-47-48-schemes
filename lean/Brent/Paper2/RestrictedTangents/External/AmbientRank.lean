import Brent.Paper2.RestrictedTangents.External.Data
import Brent.Paper2.Rank.CheckBlocks
import Brent.Census.Minors

/-! Sparse equation-first rank certificates. The selected minor is
never read from an archived dense Jacobian. Each equation has at
most 144 nonzero contributions, and a checked inverse coordinate map
projects these into the selected minor. -/
namespace Brent.Paper2.RestrictedTangents.External
open Brent Brent.Paper2.Early.RationalFamilies Brent.PackedRank
open scoped BigOperators

abbrev IntPoint := Decomposition Int (Fin 4) (Fin 48)
abbrev E := EquationIndex (Fin 4)
abbrev X := Variable (Fin 4) (Fin 48)

def markNumerator (i : Fin 2) (q : Coeffs) : Int :=
  if i = 0 then 16*q.getD 0 0 + 4*q.getD 1 0 + q.getD 2 0
  else eval (2 : Int) q

/-- The integer models are 32 D(1/4) and 16 D(2), respectively. -/
def markPoint (i : Fin 2) : IntPoint where
  u s a := markNumerator i (Lwh.family.u a s)
  v s a := markNumerator i (Lwh.family.v a s)
  w s a := markNumerator i (Lwh.family.w a s)

def equationCoordinate (e : E) : Mode → Entry
  | .u => e.1
  | .v => e.2.1
  | .w => e.2.2

def equationCoefficient (p : IntPoint) (e : E) (s : Fin 48) : Mode → Int
  | .u => p.v s e.2.1 * p.w s e.2.2
  | .v => p.u s e.1 * p.w s e.2.2
  | .w => p.u s e.1 * p.v s e.2.1

def equationPart (p : IntPoint) (e : E) (m : Mode) : SparseRow.Row :=
  SparseRow.ofIndexed fun s : Fin 48 =>
    ((variableNumber 48 (s,m,equationCoordinate e m)).val,
      equationCoefficient p e s m)

theorem coefficient_append (x : Nat) (a b : SparseRow.Row) :
    SparseRow.coefficient x (a ++ b) =
      SparseRow.coefficient x a + SparseRow.coefficient x b := by
  induction a with
  | nil => simp [SparseRow.coefficient]
  | cons hd tl ih =>
    rcases hd with ⟨k,v⟩
    simp only [List.cons_append,SparseRow.coefficient,ih]
    rw [add_assoc]

theorem equationPart_correct (p : IntPoint) (e : E) (m n : Mode)
    (s : Fin 48) (a : Entry) :
    SparseRow.coefficient (variableNumber 48 (s,n,a)).val (equationPart p e m) =
      if m = n ∧ equationCoordinate e m = a then equationCoefficient p e s m else 0 := by
  rw [equationPart,SparseRow.coefficient_ofIndexed]
  simp only [Fin.val_inj,Equiv.apply_eq_iff_eq,Prod.mk.injEq]
  rw [Finset.sum_eq_single s]
  · simp
  · intro t _ ht
    simp [ht]
  · simp

def equationRow (p : IntPoint) (e : E) : SparseRow.Row :=
  equationPart p e .u ++ equationPart p e .v ++ equationPart p e .w

theorem equationRow_correct (p : IntPoint) (e : E) (x : X) :
    SparseRow.coefficient (variableNumber 48 x).val (equationRow p e) =
      p.jacobianColumn x e.1 e.2.1 e.2.2 := by
  rcases x with ⟨s,m,a⟩
  cases m <;> simp [equationRow,coefficient_append,equationPart_correct,
    equationCoordinate,equationCoefficient,Decomposition.jacobianColumn_eq,eq_comm]

def reindexRow {n : Nat} (lookup : Nat → Option (Fin n)) :
    SparseRow.Row → SparseRow.Row
  | [] => []
  | (k,v) :: xs =>
    match lookup k with
    | none => reindexRow lookup xs
    | some j => (j.val,v) :: reindexRow lookup xs

theorem reindexRow_correct {n : Nat} (lookup : Nat → Option (Fin n))
    (k : Nat) (j : Fin n) (h : ∀ i, lookup i = some j ↔ i = k)
    (xs : SparseRow.Row) :
    SparseRow.coefficient j.val (reindexRow lookup xs) =
      SparseRow.coefficient k xs := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨i,v⟩
    cases hi : lookup i with
    | none =>
      have hk : i ≠ k := by
        intro hk
        have he := (h i).mpr hk
        rw [hi] at he
        cases he
      simp [reindexRow,hi,SparseRow.coefficient,ih,hk]
    | some a =>
      by_cases ha : a = j
      · subst a
        have hk := (h i).mp hi
        simp [reindexRow,hi,SparseRow.coefficient,ih,hk]
      · have hk : i ≠ k := by
          intro hk
          have he := (h i).mpr hk
          rw [hi] at he
          exact ha (Option.some.inj he)
        have hv : a.val ≠ j.val := fun he => ha (Fin.ext he)
        simp [reindexRow,hi,SparseRow.coefficient,ih,hk,hv]

def ambientJacobian (p : IntPoint) : Matrix (Fin 4096) (Fin 2304) Int :=
  fun e x =>
    let abc := equationNumber.symm e
    p.jacobianColumn ((variableNumber 48).symm x) abc.1 abc.2.1 abc.2.2

structure AmbientRankWitness where
  variables : Array (Fin 2304)
  equations : Array (Fin 4096)
  inverse : Array (Option (Fin 2153))
  reduced : Fin 2153 → Row
  operations : Fin 2153 → List (Fin 2153 × Fin 3)

def AmbientRankWitness.var (w : AmbientRankWitness) (i : Fin 2153) : Fin 2304 :=
  w.variables.getD i.val 0

def AmbientRankWitness.eqn (w : AmbientRankWitness) (i : Fin 2153) : Fin 4096 :=
  w.equations.getD i.val 0

def AmbientRankWitness.lookup (w : AmbientRankWitness) (k : Nat) :
    Option (Fin 2153) :=
  match w.inverse.getD k none with
  | none => none
  | some j => if (w.var j).val = k then some j else none

theorem AmbientRankWitness.lookup_sound (w : AmbientRankWitness) (k : Nat)
    (j : Fin 2153) (h : w.lookup k = some j) : k = (w.var j).val := by
  unfold AmbientRankWitness.lookup at h
  split at h
  · contradiction
  · split_ifs at h with he
    · have hh := Option.some.inj h
      subst j
      exact he.symm
    · contradiction

theorem AmbientRankWitness.lookup_exact (w : AmbientRankWitness)
    (hinv : ∀ j, w.lookup (w.var j).val = some j)
    (k : Nat) (j : Fin 2153) :
    w.lookup k = some j ↔ k = (w.var j).val := by
  constructor
  · exact w.lookup_sound k j
  · rintro rfl
    exact hinv j

def AmbientRankWitness.original (w : AmbientRankWitness) (p : IntPoint)
    (i : Fin 2153) : SparseRow.Row :=
  reindexRow w.lookup (equationRow p (equationNumber.symm (w.eqn i)))

theorem AmbientRankWitness.original_correct (w : AmbientRankWitness)
    (p : IntPoint) (hinv : ∀ j, w.lookup (w.var j).val = some j)
    (i j : Fin 2153) :
    SparseRow.decode (K:=ZMod 3) Fin.val (w.original p i) j =
      (ambientJacobian p (w.eqn i) (w.var j) : ZMod 3) := by
  rw [SparseRow.decode,AmbientRankWitness.original,
    reindexRow_correct w.lookup _ j (fun k => w.lookup_exact hinv k j)]
  have h := equationRow_correct p (equationNumber.symm (w.eqn i))
    ((variableNumber 48).symm (w.var j))
  simpa [ambientJacobian] using congrArg (fun z : Int => (z : ZMod 3)) h

def AmbientRankWitness.trace (w : AmbientRankWitness) : Trace 2153 2153 2153 where
  reduced := w.reduced
  operations := w.operations
  select := id
  pivot i := ⟨2152-i.val, by omega⟩
  cover i := some i

theorem AmbientRankWitness.order (w : AmbientRankWitness) :
    ∀ i j : Fin 2153, i < j → w.trace.pivot j < w.trace.pivot i := by
  intro i j h
  change i.val < j.val at h
  change 2152-j.val < 2152-i.val
  omega

theorem AmbientRankWitness.coverage (w : AmbientRankWitness) :
    ∀ i, checkCover w.trace i = true := by
  intro i
  simp [checkCover,AmbientRankWitness.trace]

theorem AmbientRankWitness.minor_rank (w : AmbientRankWitness) (p : IntPoint)
    (hi : ∀ j, w.lookup (w.var j).val = some j)
    (hs : ∀ i, checkStep 3 (w.original p) w.trace i = true)
    (hp : ∀ i, checkPivot 3 w.trace i = true) :
    (((ambientJacobian p).submatrix w.eqn w.var).map (Int.castRingHom (ZMod 3))).rank =
      2153 := by
  have h := rank_of_checks (p:=3) (by decide) (Equiv.refl (Fin 2153))
    (w.original p) w.trace hs hp w.coverage w.order
  rw [Matrix.rank_eq_finrank_span_row]
  have he : (fun i : Fin 2153 => SparseRow.decode (K:=ZMod 3)
    (fun j : Fin 2153 => ((Equiv.refl (Fin 2153)) j).val) (w.original p i)) =
    (((ambientJacobian p).submatrix w.eqn w.var).map
      (Int.castRingHom (ZMod 3))).row := by
    funext i j
    exact w.original_correct p hi i j
  rwa [he] at h

theorem AmbientRankWitness.ambient_rank_ge (w : AmbientRankWitness) (p : IntPoint)
    (hi : ∀ j, w.lookup (w.var j).val = some j)
    (hs : ∀ i, checkStep 3 (w.original p) w.trace i = true)
    (hp : ∀ i, checkPivot 3 w.trace i = true) :
    2153 ≤ ((ambientJacobian p).map (Int.castRingHom (ZMod 3))).rank := by
  let M := (ambientJacobian p).map (Int.castRingHom (ZMod 3))
  have hr : (M.submatrix w.eqn w.var).rank = 2153 := w.minor_rank p hi hs hp
  obtain ⟨f,g,hfg⟩ := Census.Minors.exists_minor_ne_zero _ (n:=2153) hr.ge
  by_contra hn
  exact hfg (Census.Minors.det_submatrix_eq_zero M (w.eqn ∘ f) (w.var ∘ g) (by omega))

end Brent.Paper2.RestrictedTangents.External

#print axioms Brent.Paper2.RestrictedTangents.External.AmbientRankWitness.ambient_rank_ge
