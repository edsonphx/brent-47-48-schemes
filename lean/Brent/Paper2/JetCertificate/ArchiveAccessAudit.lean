import Brent.Paper2.JetCertificate.ArchivePublication

/-! Total-access consequences of the existing 65 exact layout checks.
A zero returned by an out-of-bounds default is not an archive entry. -/
namespace Brent.Paper2.JetCertificate
open Brent

/-- Every higher-order row and packed word physically exists and the
stored word lies below its declared 384-digit storage bound. -/
theorem archived_word_present (d : Degree) (hd : 2 ≤ d.val)
    (i : Fin (words d.val).length) (ch : Fin 6) :
    ∃ row : Array Nat,
      (archiveBlock d.val (i.val/128))[i.val%128]? = some row ∧
      row.size = 6 ∧
      row[ch.val]? = some (archiveWord d.val i.val ch.val) ∧
      archiveWord d.val i.val ch.val < 2^(384 * storageWidth d.val) := by
  let a := archiveBlock d.val (i.val/128)
  let n := min 128 ((words d.val).length - 128*(i.val/128))
  have hi := i.isLt
  have hblock : 128*(i.val/128) < (words d.val).length := by omega
  have h := archived_layout d hd (i.val/128) hblock
  have hp : decide (a.size = n) = true ∧
      a.all (fun row => decide (row.size = 6) &&
        row.all (fun v => decide (v < 2^(384 * storageWidth d.val)))) = true :=
    Bool.and_eq_true_iff.mp h
  have hs : a.size = n := of_decide_eq_true hp.1
  have hr : i.val%128 < a.size := by
    rw [hs]
    change i.val%128 < min 128 ((words d.val).length - 128*(i.val/128))
    apply lt_min
    · omega
    · omega
  let row := a[i.val%128]'hr
  have hrow : decide (row.size = 6) = true ∧
      row.all (fun v => decide (v < 2^(384 * storageWidth d.val))) = true :=
    Bool.and_eq_true_iff.mp (Array.all_eq_true.mp hp.2 _ hr)
  have hsize : row.size = 6 := of_decide_eq_true hrow.1
  have hc : ch.val < row.size := by rw [hsize]; exact ch.isLt
  have hword : archiveWord d.val i.val ch.val = row[ch.val]'hc := by
    change ((a.getD (i.val%128) #[]).getD ch.val 0) = _
    simp only [Array.getD_eq_getD_getElem?, Array.getD_getElem?,
      dif_pos hr, dif_pos hc]
  refine ⟨row, ?_, hsize, ?_, ?_⟩
  · exact Array.getElem?_eq_getElem hr
  · rw [hword]
    exact Array.getElem?_eq_getElem hc
  · rw [hword]
    exact of_decide_eq_true (Array.all_eq_true.mp hrow.2 _ hc)

/-- No silent default is used by any higher-degree coefficient
access, including the original quadratic ordering and the sextic tail. -/
theorem archived_coefficient_present (d : Degree) (hd : 2 ≤ d.val)
    (i : Fin (words d.val).length) (j : Fin 2304) :
    ∃ row : Array Nat, ∃ word : Nat,
      (archiveBlock d.val (i.val/128))[i.val%128]? = some row ∧
      row.size = 6 ∧ row[j.val/384]? = some word ∧
      word < 2^(384 * storageWidth d.val) ∧
      archiveCoeff d.val i.val j.val =
        decodeSigned ((word >>> (storageWidth d.val*(j.val%384))) %
          (2^storageWidth d.val)) := by
  have hj := j.isLt
  let ch : Fin 6 := ⟨j.val/384, by omega⟩
  obtain ⟨row, hr, hs, hw, hb⟩ := archived_word_present d hd i ch
  exact ⟨row, archiveWord d.val i.val ch.val, hr, hs, hw, hb, rfl⟩

end Brent.Paper2.JetCertificate

#print axioms Brent.Paper2.JetCertificate.archived_word_present
#print axioms Brent.Paper2.JetCertificate.archived_coefficient_present
