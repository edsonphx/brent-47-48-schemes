import Brent.Paper2.JetCertificate.ArchiveData
import Brent.Paper2.JetCertificate.HomogeneousResidual

/-! Chunk-local replay of the original signed coefficient archive.
The specification still uses archiveCoeff. The evaluator visits an
active archive word once per 384-coordinate chunk and decodes its
digits in low-to-high order. There is no replacement coefficient data,
external arithmetic oracle, or assumed layout. -/
namespace Brent.Paper2.JetCertificate
open Brent
open scoped BigOperators

/-- Successive low digits of exactly the original zigzag representation. -/
def decodeChunkList (width : Nat) : Nat → Nat → List Int
  | 0, _ => []
  | n+1, w =>
    decodeSigned (w % (2^width)) :: decodeChunkList width n (w >>> width)

/-- Each streamed digit is the original arbitrary-index digit. -/
theorem decodeChunkList_get (width n w k : Nat) (hk : k < n) :
    (decodeChunkList width n w)[k]? =
      some (decodeSigned ((w >>> (width*k)) % (2^width))) := by
  induction n generalizing w k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => simp [decodeChunkList]
    | succ k =>
      simp only [decodeChunkList, List.getElem?_cons_succ]
      rw [ih (w >>> width) k (by omega), Nat.mul_succ,
        Nat.add_comm (width*k) width, Nat.shiftRight_add]

def decodeChunk (width word : Nat) : Array Int :=
  (decodeChunkList width 384 word).toArray

theorem decodeChunk_getD (width word : Nat) (k : Fin 384) :
    (decodeChunk width word).getD k.val 0 =
      decodeSigned ((word >>> (width*k.val)) % (2^width)) := by
  simp only [decodeChunk, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    decodeChunkList_get width 384 word k.val k.isLt, Option.getD_some]

/-- Decode only until the packed word is exhausted. Any remaining
high digits are literally zero, and the archive accessor supplies
zero for every omitted suffix coordinate. Interior zeros are retained. -/
def decodeTrimmedChunkList (width : Nat) : Nat → Nat → List Int
  | 0, _ => []
  | n+1, w =>
    if w = 0 then [] else
      decodeSigned (w % (2^width)) ::
        decodeTrimmedChunkList width n (w >>> width)

/-- Unlike the fixed-length list specification, the trimmed list need
not have an entry at k: the zero fallback is part of the exact statement. -/
theorem decodeTrimmedChunkList_getD (width n w k : Nat) (hk : k < n) :
    ((decodeTrimmedChunkList width n w)[k]?).getD 0 =
      decodeSigned ((w >>> (width*k)) % (2^width)) := by
  induction n generalizing w k with
  | zero => omega
  | succ n ih =>
    by_cases hw : w = 0
    · subst w
      simp [decodeTrimmedChunkList, decodeSigned]
    · cases k with
      | zero =>
        simp [decodeTrimmedChunkList, hw]
      | succ k =>
        simp only [decodeTrimmedChunkList, if_neg hw, List.getElem?_cons_succ]
        rw [ih (w >>> width) k (by omega), Nat.mul_succ,
          Nat.add_comm (width*k) width, Nat.shiftRight_add]

/-- Carry the digit modulus unchanged through the streamed decoder.
This avoids recomputing the same power at each recursive digit. -/
def decodeTrimmedChunkListWithBase (width base : Nat) : Nat → Nat → List Int
  | 0, _ => []
  | n+1, w =>
    if w = 0 then [] else
      decodeSigned (w % base) ::
        decodeTrimmedChunkListWithBase width base n (w >>> width)

theorem decodeTrimmedChunkListWithBase_eq (width n w : Nat) :
    decodeTrimmedChunkListWithBase width (2^width) n w =
      decodeTrimmedChunkList width n w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    by_cases h : w = 0 <;>
      simp [decodeTrimmedChunkListWithBase, decodeTrimmedChunkList, h, ih]

def decodeNonzeroChunk (width word : Nat) : Array Int :=
  let base := 2^width
  (decodeTrimmedChunkListWithBase width base 384 word).toArray

theorem decodeNonzeroChunk_getD (width word : Nat) (k : Fin 384) :
    (decodeNonzeroChunk width word).getD k.val 0 =
      decodeSigned ((word >>> (width*k.val)) % (2^width)) := by
  simp only [decodeNonzeroChunk, decodeTrimmedChunkListWithBase_eq,
    Array.getD_eq_getD_getElem?, List.getElem?_toArray]
  exact decodeTrimmedChunkList_getD width 384 word k.val k.isLt

/-- A zero-weight row need not be decoded. The equality proof below
covers arbitrary plans, including ones that retain zero-weight rows. -/
def archiveChunkRows (w : NodePlan) (d : Degree) (ch : Fin 6) :
    Array (Array Int) :=
  Array.ofFn (fun i : Fin (words d.val).length =>
    if w.weightAt d i = 0 then #[] else
      decodeNonzeroChunk (storageWidth d.val) (archiveWord d.val i.val ch.val))

theorem archiveChunkRows_getD (w : NodePlan) (d : Degree) (ch : Fin 6)
    (i : Fin (words d.val).length) :
    (archiveChunkRows w d ch).getD i.val #[] =
      if w.weightAt d i = 0 then #[] else
        decodeNonzeroChunk (storageWidth d.val) (archiveWord d.val i.val ch.val) := by
  simp only [archiveChunkRows, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
    dif_pos i.isLt, Option.getD_some]

/-- Materialize only one degree/chunk at a time. The original row and
weight are shared across all 384 coordinates of this chunk. -/
def archiveChunkFactorRow (w : NodePlan) (d : Degree) (ch : Fin 6) :
    Array Int :=
  let active := w.active d
  let weights := Array.ofFn (w.weightAt d)
  let rows := archiveChunkRows w d ch
  Array.ofFn (fun k : Fin 384 =>
    ∑ i ∈ active, (rows.getD i.val #[]).getD k.val 0 * weights.getD i.val 0)

theorem archiveChunkFactorRow_getD (w : NodePlan) (d : Degree)
    (ch : Fin 6) (k : Fin 384) :
    (archiveChunkFactorRow w d ch).getD k.val 0 =
      ∑ i ∈ w.active d,
        archiveCoeff d.val i.val (384*ch.val+k.val) * w.weightAt d i := by
  have he : (archiveChunkFactorRow w d ch).getD k.val 0 =
      ∑ i ∈ w.active d,
        ((archiveChunkRows w d ch).getD i.val #[]).getD k.val 0 *
          w.weightAt d i := by
    simp only [archiveChunkFactorRow, Array.getD_eq_getD_getElem?,
      Array.getElem?_ofFn, dif_pos k.isLt, Option.getD_some]
    apply Finset.sum_congr rfl
    intro i _
    simp only [dif_pos i.isLt, Option.getD_some]
  rw [he]
  apply Finset.sum_congr rfl
  intro i _
  rw [archiveChunkRows_getD]
  by_cases hz : w.weightAt d i = 0
  · simp [hz]
  · rw [if_neg hz, decodeNonzeroChunk_getD]
    have hk := k.isLt
    have hdiv : (384*ch.val+k.val)/384 = ch.val := by omega
    have hmod : (384*ch.val+k.val)%384 = k.val := by omega
    simp only [archiveCoeff, archiveDigit, hdiv, hmod]

/-- Keep the original six-word row reference once per nonzero-weight
monomial. An option distinguishes an omitted row from an actual empty
archive row, without relying on a shape assumption. -/
def archivePackedRowCache (w : NodePlan) (d : Degree) :
    Array (Option (Array Nat)) :=
  Array.ofFn (fun i : Fin (words d.val).length =>
    if w.weightAt d i = 0 then none else
      some ((archiveBlock d.val (i.val/128)).getD (i.val%128) #[]))

def archiveChunkRowsCached (d : Degree) (ch : Fin 6)
    (rows : Array (Option (Array Nat))) : Array (Array Int) :=
  Array.ofFn (fun i : Fin (words d.val).length =>
    match rows.getD i.val none with
    | none => #[]
    | some row => decodeNonzeroChunk (storageWidth d.val) (row.getD ch.val 0))

theorem archiveChunkRowsCached_eq (w : NodePlan) (d : Degree) (ch : Fin 6) :
    archiveChunkRowsCached d ch (archivePackedRowCache w d) =
      archiveChunkRows w d ch := by
  unfold archiveChunkRowsCached archivePackedRowCache archiveChunkRows
  apply congrArg (fun f : Fin (words d.val).length → Array Int => Array.ofFn f)
  funext i
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
    dif_pos i.isLt, Option.getD_some]
  by_cases h : w.weightAt d i = 0
  · simp [h]
  · simp only [if_neg h, archiveWord, Array.getD_eq_getD_getElem?]

/-- The support, weights and selected archive row references are shared
by all six coordinate chunks. Only the decoded current chunk is large. -/
def archiveChunkFactorRowCached (d : Degree)
    (active : Finset (Fin (words d.val).length)) (weights : Array Int)
    (packed : Array (Option (Array Nat))) (ch : Fin 6) : Array Int :=
  let rows := archiveChunkRowsCached d ch packed
  Array.ofFn (fun k : Fin 384 =>
    ∑ i ∈ active, (rows.getD i.val #[]).getD k.val 0 * weights.getD i.val 0)

theorem archiveChunkFactorRowCached_eq (w : NodePlan) (d : Degree) (ch : Fin 6) :
    archiveChunkFactorRowCached d (w.active d) (Array.ofFn (w.weightAt d))
      (archivePackedRowCache w d) ch = archiveChunkFactorRow w d ch := by
  unfold archiveChunkFactorRowCached archiveChunkFactorRow
  rw [archiveChunkRowsCached_eq]

/-- Reassemble the original 2304-coordinate factor row, with no
change of summand, mode, matrix entry, or monomial order. -/
def archiveDegreeRow (w : NodePlan) (d : Degree) : Array Int :=
  let active := w.active d
  let weights := Array.ofFn (w.weightAt d)
  let packed := archivePackedRowCache w d
  let chunks := Array.ofFn (archiveChunkFactorRowCached d active weights packed)
  Array.ofFn (fun j : Fin 2304 =>
    (chunks.getD (j.val/384) #[]).getD (j.val%384) 0)

theorem archiveDegreeRow_getD (c : JetRows) (w : NodePlan) (d : Degree)
    (x : V) (hc : ∀ i x,
      c d i x = archiveCoeff d.val i.val (variableNumber 48 x).val) :
    (archiveDegreeRow w d).getD (variableNumber 48 x).val 0 =
      factorValueWithPlan c w d x := by
  let j := variableNumber 48 x
  have hjlt : j.val < 2304 := j.isLt
  let ch : Fin 6 := ⟨j.val/384, by omega⟩
  let k : Fin 384 := ⟨j.val%384, Nat.mod_lt _ (by decide)⟩
  have hj : 384*ch.val+k.val = j.val := by
    change 384*(j.val/384)+j.val%384 = j.val
    omega
  change (archiveDegreeRow w d).getD j.val 0 = _
  have hget : (archiveDegreeRow w d).getD j.val 0 =
      (archiveChunkFactorRow w d ch).getD k.val 0 := by
    have hch : j.val/384 < 6 := ch.isLt
    simp only [archiveDegreeRow, Array.getD_eq_getD_getElem?,
      Array.getElem?_ofFn, dif_pos j.isLt, dif_pos hch, Option.getD_some,
      archiveChunkFactorRowCached_eq]
  rw [hget, archiveChunkFactorRow_getD, hj]
  unfold factorValueWithPlan
  apply Finset.sum_congr rfl
  intro i _
  rw [hc i x]

/-- Degree zero and one retain their original small-table accessors;
only higher degrees use the streamed archive representation. -/
def archiveReplayRows (c : JetRows) (w : NodePlan) : Array (Array Int) :=
  Array.ofFn (fun d : Degree =>
    if 2 ≤ d.val then archiveDegreeRow w d else factorRowWithPlan c w d)

theorem archiveReplayRows_eq (c : JetRows) (w : NodePlan)
    (hc : ∀ (d : Degree) (i : Fin (words d.val).length) (x : V),
      2 ≤ d.val →
      c d i x = archiveCoeff d.val i.val (variableNumber 48 x).val) :
    nodeFactorAt (archiveReplayRows c w) = nodeFactorAt (nodeFactorRows c w) := by
  funext d x
  simp only [nodeFactorAt, archiveReplayRows, nodeFactorRows,
    Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dif_pos d.isLt,
    Option.getD_some]
  by_cases hd : 2 ≤ d.val
  · rw [if_pos hd]
    have h := (archiveDegreeRow_getD c w d x (fun i y => hc d i y hd)).trans
      (factorRowWithPlan_getD c w d x).symm
    simpa only [Array.getD_eq_getD_getElem?] using h
  · rw [if_neg hd]

end Brent.Paper2.JetCertificate

#print axioms Brent.Paper2.JetCertificate.decodeChunkList_get
#print axioms Brent.Paper2.JetCertificate.decodeTrimmedChunkList_getD
#print axioms Brent.Paper2.JetCertificate.decodeTrimmedChunkListWithBase_eq
#print axioms Brent.Paper2.JetCertificate.decodeNonzeroChunk_getD
#print axioms Brent.Paper2.JetCertificate.archiveChunkFactorRow_getD
#print axioms Brent.Paper2.JetCertificate.archiveChunkRowsCached_eq
#print axioms Brent.Paper2.JetCertificate.archiveChunkFactorRowCached_eq
#print axioms Brent.Paper2.JetCertificate.archiveReplayRows_eq
