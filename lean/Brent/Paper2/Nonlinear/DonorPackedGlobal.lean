import Brent.Paper2.Nonlinear.DonorPackedFlat
import Brent.Paper2.Nonlinear.DonorPackedIndex
import Brent.Paper2.Nonlinear.DonorPackedTight
import Brent.Paper2.Nonlinear.DonorPackedLive
import Brent.Paper2.Nonlinear.DonorPackedCanonical
import Brent.Paper2.Nonlinear.DonorPackedFast

/-! Global two-pass replay. First intern all physical roots under the
coefficient-bound algebra. Then choose one common radix, replay all
roots under the packed-integer algebra, and independently check every
root's content, strict coefficient bound, support box and exact zero.
The second pass traverses the very same topology, without re-interning.
Soundness is independent of the chosen radix or interning order. -/

namespace Brent.Paper2.Nonlinear.DonorPackedGlobal
open Brent.Paper2.Archive
open DonorPackedSoundness
open DonorPackedTree (Tree Packed Box)
set_option Elab.async false

structure Summary where
  mass : ℤ
  peak : ℤ
  profile : DonorPackedTight.Frame DonorPackedTight.Bounds
  content : ℤ
  box : Box

def ofTree (t : Tree) : Summary :=
  ⟨DonorPackedTree.mass t, DonorPackedSlice.uniformPeak t,
    DonorPackedTight.profile t, DonorPackedContent.content t,
    DonorPackedTree.box t⟩

def leaf (p : S) : Summary :=
  ⟨l1 p, DonorPackedSlice.peak p,
    DonorPackedTight.leafProfile p,
    DonorPackedContent.leafContent p, DonorPackedTree.leafBox p⟩

def add (a b : Summary) : Summary :=
  ⟨a.mass + b.mass, a.peak + b.peak,
    DonorPackedTight.addFrame DonorPackedTight.Bounds.add a.profile b.profile,
    (Int.gcd a.content b.content : ℤ),
    DonorPackedTree.join a.box b.box⟩

def mul (a b : Summary) : Summary :=
  ⟨a.mass * b.mass, min (a.mass * b.peak) (a.peak * b.mass),
    DonorPackedTight.mulFrame DonorPackedTight.Bounds.add DonorPackedTight.Bounds.mul
      a.profile b.profile, a.content * b.content,
    DonorPackedTree.productBox a.box b.box⟩

def summaries : DonorPackedFlat.Algebra Summary :=
  ⟨leaf,add,add,mul⟩

theorem fold_summaries (t : Tree) :
    DonorPackedFlat.fold summaries t = ofTree t := by
  induction t with
  | leaf p => rfl
  | add a b ha hb =>
    simp only [DonorPackedFlat.fold, ha, hb] <;> rfl
  | sub a b ha hb =>
    simp only [DonorPackedFlat.fold, ha, hb] <;> rfl
  | mul a b ha hb =>
    simp only [DonorPackedFlat.fold, ha, hb] <;> rfl

def topology (ts : List Tree) : List Nat × DonorPackedFlat.Graph Summary :=
  DonorPackedIndex.build summaries ts

def summaryForest (ts : List Tree) : List Summary × DonorPackedFlat.Graph Summary :=
  let g := topology ts
  (g.1.map (DonorPackedFlat.read summaries g.2),g.2)

theorem summaryForest_sound (ts : List Tree) :
    (summaryForest ts).1 = ts.map ofTree := by
  change (DonorPackedIndex.build summaries ts).1.map
    (DonorPackedFlat.read summaries (DonorPackedIndex.build summaries ts).2)
      = _
  rw [DonorPackedIndex.build_sound]
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [List.map_cons, fold_summaries, ih]

def sharedPacked (bits : Nat) (ts : List Tree) : List Packed :=
  let g := topology ts
  let p := DonorPackedFlat.replayGraph (DonorPackedFlat.packing bits) g.2
  g.1.map (DonorPackedFlat.read (DonorPackedFlat.packing bits) p)

theorem sharedPacked_sound (bits : Nat) (ts : List Tree) :
    sharedPacked bits ts = ts.map (DonorPackedTree.packedBits bits) := by
  unfold sharedPacked topology
  dsimp only
  rw [DonorPackedIndex.replayRoots_sound]
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [List.map_cons, DonorPackedFlat.fold_packing, ih]

def Summary.bound (s : Summary) : ℤ :=
  min s.peak (DonorPackedTight.peak s.profile)

theorem bound_sound (t : Tree) (d : E) :
    |(formal (DonorPackedTree.raw t)).coeff d| ≤ (ofTree t).bound := by
  exact le_min (DonorPackedSlice.uniformPeak_sound t d) (DonorPackedTight.bound_sound t d)

def Summary.positiveContent (s : Summary) : ℤ :=
  if 0 < s.content then s.content else 1

def Summary.bits (s : Summary) : Nat :=
  max 1 (((s.bound.natAbs / s.positiveContent.natAbs).log2) + 1)

def commonBits : List Summary → Nat
  | [] => 1
  | s :: ss => max s.bits (commonBits ss)

def checkAtRadix (B : ℤ) (s : Summary) (v : Packed) : Bool :=
  let g := s.positiveContent
  decide (1 < B ∧ 0 < g ∧ s.bound < g * B ∧ WidthOK s.box.lo s.box.hi) &&
    decide (v.value = 0)

def checkAt (bits : Nat) (s : Summary) (v : Packed) : Bool :=
  checkAtRadix ((2 : ℤ)^bits) s v

theorem checkAt_sound_of_unpack {R : Type*} [CommRing R] (x : Fin 6 → R)
    (bits : Nat) (t : Tree) (v : Packed)
    (hv : DonorPackedTree.unpack ((2:ℤ)^bits) v =
      DonorPackedTree.evaluate (coordinates ((2:ℤ)^bits)) t)
    (h : checkAt bits (ofTree t) v = true) :
    DonorPackedTree.evaluate x t = 0 := by
  let B : ℤ := 2^bits
  have hh : (1 < B ∧ 0 < DonorPackedContent.positiveContent t ∧
      (ofTree t).bound < DonorPackedContent.positiveContent t * B ∧
      WidthOK (DonorPackedTree.box t).lo (DonorPackedTree.box t).hi) ∧
      v.value = 0 := by
    simpa [checkAt, checkAtRadix, ofTree, Summary.positiveContent,
      DonorPackedContent.positiveContent, Bool.and_eq_true, B] using h
  have hz : MvPolynomial.eval₂Hom (RingHom.id ℤ) (coordinates B)
      (formal (DonorPackedTree.raw t)) = 0 := by
    have hid : Int.castRingHom ℤ = RingHom.id ℤ := by ext n; simp
    rw [← hid, eval_formal, DonorPackedTree.evaluate_raw,
      ← hv]
    simp [DonorPackedTree.unpack, hh.2]
  have hf := DonorPackedContent.zero_of_packed_content
    (formal (DonorPackedTree.raw t)) B (DonorPackedContent.positiveContent t)
    hh.1.1 hh.1.2.1 (DonorPackedTree.box t).lo (DonorPackedTree.box t).hi
    hh.1.2.2.2 (DonorPackedTree.support_in_box t)
    (fun d _ => DonorPackedContent.coeff_dvd t d)
    (fun d _ => (bound_sound t d).trans_lt hh.1.2.2.1) hz
  have he := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom R) x) hf
  simpa only [eval_formal, DonorPackedTree.evaluate_raw, map_zero] using he

theorem checkAt_sound {R : Type*} [CommRing R] (x : Fin 6 → R)
    (bits : Nat) (t : Tree)
    (h : checkAt bits (ofTree t) (DonorPackedTree.packedBits bits t) = true) :
    DonorPackedTree.evaluate x t = 0 := by
  apply checkAt_sound_of_unpack x bits t _ _ h
  rw [DonorPackedTree.packedBits_eq,DonorPackedTree.unpack_packed]

def checkList (bits : Nat) : List Summary → List Packed → Bool
  | [], [] => true
  | s::ss, v::vs => checkAt bits s v && checkList bits ss vs
  | _, _ => false

/-- The forest uses one common radix. Pass the integer itself through
the scan so exponentiation is not repeated for every root. -/
def checkListRadix (B : ℤ) : List Summary → List Packed → Bool
  | [], [] => true
  | s::ss, v::vs => checkAtRadix B s v && checkListRadix B ss vs
  | _, _ => false

/-! The root checks require only the already-computed scalar bound,
content and box. Keep those values rather than walking each root's
coefficient profile a second time after choosing the common radix. -/
structure RootCheck where
  bound : ℤ
  content : ℤ
  box : Box

def Summary.prepare (s : Summary) : RootCheck :=
  ⟨s.bound,s.positiveContent,s.box⟩

def RootCheck.bits (r : RootCheck) : Nat :=
  max 1 ((r.bound.natAbs / r.content.natAbs).log2 + 1)

def commonPreparedBits : List RootCheck → Nat
  | [] => 1
  | r::rs => max r.bits (commonPreparedBits rs)

theorem commonPreparedBits_eq (ss : List Summary) :
    commonPreparedBits (ss.map Summary.prepare) = commonBits ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.map_cons,commonPreparedBits,commonBits,ih,
      RootCheck.bits,Summary.prepare,Summary.bits]

def RootCheck.checkAt (r : RootCheck) (B : ℤ) (v : Packed) : Bool :=
  decide (1 < B ∧ 0 < r.content ∧ r.bound < r.content * B ∧
    WidthOK r.box.lo r.box.hi) && decide (v.value = 0)

def checkPreparedList (B : ℤ) : List RootCheck → List Packed → Bool
  | [], [] => true
  | r::rs, v::vs => r.checkAt B v && checkPreparedList B rs vs
  | _, _ => false

theorem checkPreparedList_eq (B : ℤ) (ss : List Summary) (vs : List Packed) :
    checkPreparedList B (ss.map Summary.prepare) vs = checkListRadix B ss vs := by
  induction ss generalizing vs with
  | nil => cases vs <;> rfl
  | cons s ss ih =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      simp only [List.map_cons,checkPreparedList,checkListRadix,ih,
        RootCheck.checkAt,Summary.prepare,checkAtRadix]

theorem checkListRadix_eq (bits : Nat) (ss : List Summary) (vs : List Packed) :
    checkListRadix ((2 : ℤ)^bits) ss vs = checkList bits ss vs := by
  induction ss generalizing vs with
  | nil => cases vs <;> rfl
  | cons s ss ih =>
    cases vs with
    | nil => rfl
    | cons v vs => simp only [checkListRadix, checkList, checkAt, ih]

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

theorem checkListFast_sound {R : Type*} [CommRing R] (x : Fin 6 → R)
    (bits : Nat) (ts : List Tree)
    (h : checkList bits (ts.map ofTree)
      (ts.map (DonorPackedFlat.fold (DonorPackedFast.packing bits))) = true) :
    ∀ t ∈ ts, DonorPackedTree.evaluate x t = 0 := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have hh : checkAt bits (ofTree t)
        (DonorPackedFlat.fold (DonorPackedFast.packing bits) t) = true ∧
        checkList bits (ts.map ofTree)
          (ts.map (DonorPackedFlat.fold (DonorPackedFast.packing bits))) = true := by
      simpa only [List.map_cons,checkList,Bool.and_eq_true] using h
    intro u hu
    rcases List.mem_cons.mp hu with he | hm
    · subst u
      exact checkAt_sound_of_unpack x bits t _
        (DonorPackedFast.fold_unpack bits t) hh.1
    · exact ih hh.2 u hm

def checkForestRetained (ts : List Tree) : Bool :=
  let g := topology ts
  let ss := g.1.map (DonorPackedFlat.read summaries g.2)
  let bits := commonBits ss
  let p := DonorPackedFlat.replayGraph (DonorPackedFlat.packing bits) g.2
  let vs := g.1.map (DonorPackedFlat.read (DonorPackedFlat.packing bits) p)
  checkListRadix ((2 : ℤ)^bits) ss vs

theorem checkForestRetained_sound {R : Type*} [CommRing R] (x : Fin 6 → R)
    (ts : List Tree) (h : checkForestRetained ts = true) :
    ∀ t ∈ ts, DonorPackedTree.evaluate x t = 0 := by
  change checkListRadix ((2 : ℤ)^(commonBits (summaryForest ts).1)) (summaryForest ts).1
    (sharedPacked (commonBits (summaryForest ts).1) ts) = true at h
  rw [checkListRadix_eq, summaryForest_sound, sharedPacked_sound] at h
  exact checkList_sound x _ ts h

/-- Replay the original topology, retaining only values with remaining
consumers. Missing references are rejected, never interpreted as zero. -/
def checkForestLive (ts : List Tree) : Bool :=
  let g := topology ts
  let ss := g.1.map (DonorPackedFlat.read summaries g.2)
  let rs := ss.map Summary.prepare
  let bits := commonPreparedBits rs
  match DonorPackedLive.replay (DonorPackedFast.packing bits) g.1
    (DonorPackedFlat.eraseValues g.2) with
  | none => false
  | some vs => checkPreparedList ((2 : ℤ)^bits) rs vs

theorem checkForestLive_sound {R : Type*} [CommRing R] (x : Fin 6 → R)
    (ts : List Tree) (h : checkForestLive ts = true) :
    ∀ t ∈ ts, DonorPackedTree.evaluate x t = 0 := by
  let g := topology ts
  let ss := (summaryForest ts).1
  let rs := ss.map Summary.prepare
  let bits := commonPreparedBits rs
  change (match DonorPackedLive.replay (DonorPackedFast.packing bits) g.1
    (DonorPackedFlat.eraseValues g.2) with
    | none => false
    | some vs => checkPreparedList ((2 : ℤ)^bits) rs vs) = true at h
  cases he : DonorPackedLive.replay (DonorPackedFast.packing bits) g.1
    (DonorPackedFlat.eraseValues g.2) with
  | none => simp [he] at h
  | some vs =>
    have hp := DonorPackedLive.replay_sound (DonorPackedFast.packing bits) g.1
      (DonorPackedFlat.eraseValues g.2) vs he
    rw [DonorPackedFlat.replayGraph_eraseValues] at hp
    have hv : vs = ts.map (DonorPackedFlat.fold (DonorPackedFast.packing bits)) :=
      hp.trans (DonorPackedIndex.replayRoots_sound (DonorPackedFast.packing bits) summaries ts)
    have hh : checkList bits (ts.map ofTree)
        (ts.map (DonorPackedFlat.fold (DonorPackedFast.packing bits))) = true := by
      have hc : checkPreparedList ((2 : ℤ)^bits) rs vs = true := by
        simpa only [he] using h
      have hd : checkList bits ss vs = true := by
        simpa only [rs,checkPreparedList_eq,checkListRadix_eq] using hc
      simpa only [hv,ss,summaryForest_sound] using hd
    exact checkListFast_sound x bits ts hh

def canonicalRoots (ts : List Tree) : List Tree :=
  ts.map (fun t => (DonorPackedCanonical.normalize t).2)

def checkForest (ts : List Tree) : Bool :=
  checkForestLive (canonicalRoots ts)

theorem checkForest_sound {R : Type*} [CommRing R] (x : Fin 6 → R)
    (ts : List Tree) (h : checkForest ts = true) :
    ∀ t ∈ ts, DonorPackedTree.evaluate x t = 0 := by
  intro t ht
  have hm : (DonorPackedCanonical.normalize t).2 ∈ canonicalRoots ts :=
    List.mem_map.mpr ⟨t,ht,rfl⟩
  have hz := checkForestLive_sound x (canonicalRoots ts) h _ hm
  exact (DonorPackedCanonical.normalize_sound x t).symm.trans hz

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
  let g := topology (canonicalRoots ts)
  let bits := commonBits (g.1.map (DonorPackedFlat.read summaries g.2))
  ⟨ts.length, g.2.size, g.2.size, bits,
    g.2.foldl (fun n c => match c.key with | .mul _ _ => n+1 | _ => n) 0⟩

end Brent.Paper2.Nonlinear.DonorPackedGlobal
