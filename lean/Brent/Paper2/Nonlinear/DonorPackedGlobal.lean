import Brent.Paper2.Nonlinear.DonorPackedFlat

/-! Global two-pass replay. First intern all physical roots under the
coefficient-bound algebra. Then choose one common radix, replay all
roots under the packed-integer algebra, and independently check every
root's content, strict coefficient bound, support box and exact zero.
Both passes use exact flat node keys; their soundness does not depend
on the selected radix or on any particular interning order. -/

namespace Brent.Paper2.Nonlinear.DonorPackedGlobal
open Brent.Paper2.Archive
open DonorPackedSoundness
open DonorPackedTree (Tree Packed Box)
open DonorPackedFlat (Algebra)
set_option Elab.async false

structure Summary where
  mass : ℤ
  peak : ℤ
  profile : S
  content : ℤ
  box : Box

def ofTree (t : Tree) : Summary :=
  ⟨DonorPackedTree.mass t, DonorPackedSlice.uniformPeak t,
    DonorPackedSlice.profile t, DonorPackedContent.content t,
    DonorPackedTree.box t⟩

def leaf (p : S) : Summary :=
  ⟨l1 p, DonorPackedSlice.peak p,
    DonorSparseInteger.normalize (p.map DonorPackedSlice.projectTerm),
    DonorPackedContent.leafContent p, DonorPackedTree.leafBox p⟩

def add (a b : Summary) : Summary :=
  ⟨a.mass + b.mass, a.peak + b.peak,
    DonorSparseInteger.mergeAdd a.profile b.profile,
    (Int.gcd a.content b.content : ℤ),
    DonorPackedTree.join a.box b.box⟩

def mul (a b : Summary) : Summary :=
  ⟨a.mass * b.mass, min (a.mass * b.peak) (a.peak * b.mass),
    DonorSparseInteger.mul a.profile b.profile, a.content * b.content,
    DonorPackedTree.productBox a.box b.box⟩

def summaries : Algebra Summary :=
  ⟨leaf,add,add,mul⟩

theorem fold_summaries (t : Tree) :
    DonorPackedFlat.fold summaries t = ofTree t := by
  induction t with
  | leaf p => rfl
  | add a b ha hb =>
    simp only [DonorPackedFlat.fold, ha, hb]
    rfl
  | sub a b ha hb =>
    simp only [DonorPackedFlat.fold, ha, hb]
    rfl
  | mul a b ha hb =>
    simp only [DonorPackedFlat.fold, ha, hb]
    rfl

def summaryForest (ts : List Tree) : List Summary × DonorPackedFlat.Graph Summary :=
  DonorPackedFlat.compileForest summaries ts #[]

theorem summaryForest_sound (ts : List Tree) :
    (summaryForest ts).1 = ts.map ofTree := by
  rw [summaryForest, (DonorPackedFlat.compileForest_sound _ _ _
    (DonorPackedFlat.empty_valid _)).1]
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [List.map_cons, fold_summaries, ih]

def Summary.bound (s : Summary) : ℤ :=
  min s.peak (DonorPackedSlice.peak s.profile)

def Summary.positiveContent (s : Summary) : ℤ :=
  if 0 < s.content then s.content else 1

def Summary.bits (s : Summary) : Nat :=
  max 1 (((s.bound.natAbs / s.positiveContent.natAbs).log2) + 1)

def commonBits : List Summary → Nat
  | [] => 1
  | s :: ss => max s.bits (commonBits ss)

def checkAt (bits : Nat) (s : Summary) (v : Packed) : Bool :=
  let B : ℤ := 2^bits
  let g := s.positiveContent
  decide (1 < B ∧ 0 < g ∧ s.bound < g * B ∧ WidthOK s.box.lo s.box.hi) &&
    decide (v.value = 0)

theorem checkAt_sound {R : Type*} [CommRing R] (x : Fin 6 → R)
    (bits : Nat) (t : Tree)
    (h : checkAt bits (ofTree t) (DonorPackedTree.packedBits bits t) = true) :
    DonorPackedTree.evaluate x t = 0 := by
  let B : ℤ := 2^bits
  have hh : (1 < B ∧ 0 < DonorPackedContent.positiveContent t ∧
      DonorPackedSlice.bound t < DonorPackedContent.positiveContent t * B ∧
      WidthOK (DonorPackedTree.box t).lo (DonorPackedTree.box t).hi) ∧
      (DonorPackedTree.packed B t).value = 0 := by
    simpa [checkAt, ofTree, Summary.bound, Summary.positiveContent,
      DonorPackedContent.positiveContent, DonorPackedSlice.bound,
      Bool.and_eq_true, DonorPackedTree.packedBits_eq, B] using h
  have hz : MvPolynomial.eval₂Hom (RingHom.id ℤ) (coordinates B)
      (formal (DonorPackedTree.raw t)) = 0 := by
    have hid : Int.castRingHom ℤ = RingHom.id ℤ := by ext n; simp
    rw [← hid, eval_formal, DonorPackedTree.evaluate_raw,
      ← DonorPackedTree.unpack_packed]
    simp [DonorPackedTree.unpack, hh.2]
  have hf := DonorPackedContent.zero_of_packed_content
    (formal (DonorPackedTree.raw t)) B (DonorPackedContent.positiveContent t)
    hh.1.1 hh.1.2.1 (DonorPackedTree.box t).lo (DonorPackedTree.box t).hi
    hh.1.2.2.2 (DonorPackedTree.support_in_box t)
    (fun d _ => DonorPackedContent.coeff_dvd t d)
    (fun d _ => (DonorPackedSlice.bound_sound t d).trans_lt hh.1.2.2.1) hz
  have he := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom R) x) hf
  simpa only [eval_formal, DonorPackedTree.evaluate_raw, map_zero] using he

def checkList (bits : Nat) : List Summary → List Packed → Bool
  | [], [] => true
  | s::ss, v::vs => checkAt bits s v && checkList bits ss vs
  | _, _ => false

theorem checkList_sound {R : Type*} [CommRing R] (x : Fin 6 → R)
    (bits : Nat) (ts : List Tree)
    (h : checkList bits (ts.map ofTree) (ts.map (DonorPackedTree.packedBits bits)) = true) :
    ∀ t ∈ ts, DonorPackedTree.evaluate x t = 0 := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have hh : checkAt bits (ofTree t) (DonorPackedTree.packedBits bits t) = true ∧
        checkList bits (ts.map ofTree) (ts.map (DonorPackedTree.packedBits bits)) = true := by
      simpa only [List.map_cons, checkList, Bool.and_eq_true] using h
    intro u hu
    rcases List.mem_cons.mp hu with hEq | hmem
    · subst u
      exact checkAt_sound x bits t hh.1
    · exact ih hh.2 u hmem

def checkForest (ts : List Tree) : Bool :=
  let ss := (summaryForest ts).1
  let bits := commonBits ss
  let vs := (DonorPackedFlat.packedForest bits ts).1
  checkList bits ss vs

theorem checkForest_sound {R : Type*} [CommRing R] (x : Fin 6 → R)
    (ts : List Tree) (h : checkForest ts = true) :
    ∀ t ∈ ts, DonorPackedTree.evaluate x t = 0 := by
  unfold checkForest at h
  dsimp only at h
  rw [summaryForest_sound, DonorPackedFlat.packedForest_sound] at h
  exact checkList_sound x _ ts h

structure Statistics where
  roots : Nat
  summaryNodes : Nat
  packedNodes : Nat
  commonRadixBits : Nat
  largeMultiplications : Nat
  deriving Repr

/-- Diagnostic counts, not proof assumptions. Every multiplication is
counted once in the packed graph, even if it has many consumers. -/
def statistics (ts : List Tree) : Statistics :=
  let s := summaryForest ts
  let bits := commonBits s.1
  let p := DonorPackedFlat.packedForest bits ts
  ⟨ts.length, s.2.size, p.2.size, bits,
    p.2.foldl (fun n c => match c.key with | .mul _ _ => n+1 | _ => n) 0⟩

end Brent.Paper2.Nonlinear.DonorPackedGlobal
