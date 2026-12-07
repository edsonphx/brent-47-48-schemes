import Brent.Paper2.JetCertificate.NormalizedRegeneration
import Brent.Paper2.JetCertificate.OriginalGaugeChecks.Degree2
import Brent.Paper2.JetCertificate.OriginalGaugeChecks.Degree3
import Brent.Paper2.JetCertificate.OriginalGaugeChecks.Degree4
import Brent.Paper2.JetCertificate.OriginalGaugeChecks.Degree5
import Brent.Paper2.JetCertificate.OriginalGaugeChecks.Degree6

/-! Exact zero-gauge obligations for the original archive. The existing
layout checks rule out absent rows. A packed mask intersection proves
all selected zero digits without evaluating individual tensor identities
again. The pivot determinant and the identity of the historical selection
are separate from these zero-gauge checks. -/
namespace Brent.Paper2.JetCertificate.OriginalGauge
open Brent
open scoped BigOperators

theorem allBlocksChecked (d : Degree) (hd : 2 ≤ d.val)
    (b : Nat) (hb : 128*b < (words d.val).length) :
    blockCheck d.val b = true := by
  fin_cases d
  · omega
  · omega
  · have h : b < 1 := by rw [words_count.2.2.1] at hb; omega
    exact degree2Checked ⟨b,h⟩
  · have h : b < 2 := by rw [words_count.2.2.2.1] at hb; omega
    exact degree3Checked ⟨b,h⟩
  · have h : b < 6 := by rw [words_count.2.2.2.2.1] at hb; omega
    exact degree4Checked ⟨b,h⟩
  · have h : b < 16 := by rw [words_count.2.2.2.2.2.1] at hb; omega
    exact degree5Checked ⟨b,h⟩
  · have h : b < 40 := by rw [words_count.2.2.2.2.2.2] at hb; omega
    exact degree6Checked ⟨b,h⟩

private theorem digit_zero (word m width k : Nat)
    (h : word &&& m = 0)
    (hm : (m >>> (width*k)) % (2^width) = 2^width-1) :
    (word >>> (width*k)) % (2^width) = 0 := by
  have he := congrArg (fun n : Nat => (n >>> (width*k)) % (2^width)) h
  rw [Nat.shiftRight_and_distrib, Nat.and_mod_two_pow, hm,
    Nat.and_two_pow_sub_one_eq_mod] at he
  simpa using he

theorem word_mask_zero (d : Degree) (hd : 2 ≤ d.val)
    (i : Fin (words d.val).length) (ch : Fin 6) :
    archiveWord d.val i.val ch.val &&& mask d.val ch.val = 0 := by
  let a := archiveBlock d.val (i.val/128)
  have hblock : 128*(i.val/128) < (words d.val).length := by
    have := i.isLt
    omega
  have hshape := archived_layout d hd (i.val/128) hblock
  have hp : decide (a.size = min 128 ((words d.val).length - 128*(i.val/128))) = true ∧
      a.all (fun row => decide (row.size = 6) &&
        row.all (fun w => decide (w < 2^(384 * storageWidth d.val)))) = true :=
    Bool.and_eq_true_iff.mp hshape
  have hs : a.size = min 128 ((words d.val).length - 128*(i.val/128)) :=
    of_decide_eq_true hp.1
  have hr : i.val%128 < a.size := by
    rw [hs]
    have := i.isLt
    apply lt_min
    · omega
    · omega
  let row := a[i.val%128]'hr
  have h := allBlocksChecked d hd (i.val/128) hblock
  change (a.all fun row =>
    (Array.ofFn (fun j : Fin 6 =>
      decide (row.getD j.val 0 &&&
        (Array.ofFn (fun k : Fin 6 => mask d.val k.val)).getD j.val 0 = 0))).all id) = true at h
  have hrow :
      (Array.ofFn (fun j : Fin 6 =>
        decide (row.getD j.val 0 &&&
          (Array.ofFn (fun k : Fin 6 => mask d.val k.val)).getD j.val 0 = 0))).all id = true :=
    Array.all_eq_true.mp h _ hr
  have hj : ch.val < (Array.ofFn (fun j : Fin 6 =>
      decide (row.getD j.val 0 &&&
        (Array.ofFn (fun k : Fin 6 => mask d.val k.val)).getD j.val 0 = 0))).size := by
    simpa using ch.isLt
  have hm := Array.all_eq_true.mp hrow ch.val hj
  simp only [Array.getElem_ofFn, id_eq] at hm
  have hmask : (Array.ofFn (fun k : Fin 6 => mask d.val k.val)).getD ch.val 0 =
      mask d.val ch.val := by
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
      dif_pos ch.isLt, Option.getD_some]
  rw [hmask] at hm
  have hw : archiveWord d.val i.val ch.val = row.getD ch.val 0 := by
    change ((a.getD (i.val%128) #[]).getD ch.val 0) = _
    simp only [Array.getD_eq_getD_getElem?, Array.getD_getElem?, dif_pos hr, row]
  rw [hw]
  exact of_decide_eq_true hm

/-- Every coefficient in the 151 declared free coordinates is zero at
every one of the 7,997 original higher-order monomials. -/
theorem coefficient_zero (d : Degree) (hd : 2 ≤ d.val)
    (i : Fin (words d.val).length) (j : Fin 151) :
    archiveCoeff d.val i.val (freeNumber j) = 0 := by
  have hf := freeNumber_lt j
  let ch : Fin 6 := ⟨freeNumber j / 384, by omega⟩
  have hw := word_mask_zero d hd i ch
  have hm := mask_at_free d hd j
  have hz := digit_zero (archiveWord d.val i.val ch.val)
    (mask d.val ch.val) (storageWidth d.val) (freeNumber j % 384) hw hm
  change decodeSigned ((archiveWord d.val i.val (freeNumber j / 384) >>>
    (storageWidth d.val * (freeNumber j % 384))) % (2^storageWidth d.val)) = 0
  change (archiveWord d.val i.val (freeNumber j / 384) >>>
    (storageWidth d.val * (freeNumber j % 384))) % (2^storageWidth d.val) = 0 at hz
  rw [hz]
  rfl

def freeCoordinate (j : Fin 151) : V := (variableNumber 48).symm (freeIndex j)

theorem factor_zero (z : Transverse → Int) (d : Degree) (hd : 2 ≤ d.val)
    (j : Fin 151) : factorValue archivedRows z d (freeCoordinate j) = 0 := by
  rw [factorValue_eq_dense]
  apply Finset.sum_eq_zero
  intro i _
  rw [archivedRows_higher d i (freeCoordinate j) hd]
  have he : (variableNumber 48 (freeCoordinate j)).val = freeNumber j := by
    simp [freeCoordinate, freeIndex]
  rw [he, coefficient_zero d hd i j, zero_mul]

/-- A certified nonsingular minor whose complement is covered by the
literal free-coordinate set recovers the entire archived degree from
strictly lower degrees and zero gauge. No current-degree coefficient is
an input to the reconstruction. -/
theorem regenerated_of_pivot_complement (eqn : Pivot → E) (col : Pivot → V)
    (hc : Function.Injective col) (hm : (rationalPivot eqn col).det ≠ 0)
    (hcover : ∀ x : V, x ∉ Set.range col → ∃ j : Fin 151, freeCoordinate j = x)
    (z : Transverse → Int) (d : Degree) (hd : 2 ≤ d.val) :
    regenerate eqn col (factorValue archivedRows z) d 0 =
      fun x => (factorValue archivedRows z d x : Rat) := by
  apply archived_zero_gauge_regenerated eqn col hc hm z d (by omega)
  intro x hx
  obtain ⟨j,rfl⟩ := hcover x hx
  exact factor_zero z d hd j

end Brent.Paper2.JetCertificate.OriginalGauge

#print axioms Brent.Paper2.JetCertificate.OriginalGauge.coefficient_zero
#print axioms Brent.Paper2.JetCertificate.OriginalGauge.factor_zero
#print axioms Brent.Paper2.JetCertificate.OriginalGauge.regenerated_of_pivot_complement
