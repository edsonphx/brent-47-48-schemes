import Brent.Paper2.BinaryLift.Base

/-! The old rank certificate already proves all old pivot and coverage
checks, and all comparisons between old pivots. Inserting the single
new residual pivot needs only its own check and two neighbouring
comparisons. No rechecking of thousands of old rows is necessary. -/
namespace Brent.Paper2.BinaryLiftWitness
open Brent.PackedRank

private theorem insert_val (d : Delta) (j : Fin 2117) :
    (insertIndex d j).val = (if j.val < d.slot then j.val else j.val+1) := by
  unfold insertIndex
  change (if j.val < d.slot then j.val else j.val+1) % 2118 = _
  apply Nat.mod_eq_of_lt
  split_ifs <;> omega

private theorem old_val (d : Delta) (hs : d.slot < 2118) (j : Fin 2118)
    (hj : j.val ≠ d.slot) :
    (oldIndex d j).val = (if j.val < d.slot then j.val else j.val-1) := by
  unfold oldIndex
  change (if j.val < d.slot then j.val else j.val-1) % 2117 = _
  apply Nat.mod_eq_of_lt
  have h := j.isLt
  split_ifs <;> omega

private theorem insert_ne (d : Delta) (j : Fin 2117) :
    (insertIndex d j).val ≠ d.slot := by
  rw [insert_val]
  split_ifs <;> omega

private theorem old_insert (d : Delta) (hs : d.slot < 2118) (j : Fin 2117) :
    oldIndex d (insertIndex d j) = j := by
  apply Fin.ext
  rw [old_val d hs _ (insert_ne d j), insert_val]
  split_ifs <;> omega

private theorem insert_old (d : Delta) (hs : d.slot < 2118) (j : Fin 2118)
    (hj : j.val ≠ d.slot) : insertIndex d (oldIndex d j) = j := by
  apply Fin.ext
  rw [insert_val, old_val d hs j hj]
  split_ifs <;> omega

private theorem select_insert (t : Trace 2256 4096 2117) (d : Delta)
    (hs : d.slot < 2118) (j : Fin 2117) :
    (extendTrace t d).select (insertIndex d j) = (t.select j).castSucc := by
  change (if (insertIndex d j).val = d.slot then Fin.last 2256
    else (t.select (oldIndex d (insertIndex d j))).castSucc) = _
  rw [if_neg (insert_ne d j), old_insert d hs j]

private theorem pivot_insert (t : Trace 2256 4096 2117) (d : Delta)
    (hs : d.slot < 2118) (j : Fin 2117) :
    (extendTrace t d).pivot (insertIndex d j) = t.pivot j := by
  change (if (insertIndex d j).val = d.slot then d.pivot
    else t.pivot (oldIndex d (insertIndex d j))) = _
  rw [if_neg (insert_ne d j), old_insert d hs j]

private theorem pivot_at (t : Trace 2256 4096 2117) (d : Delta)
    (j : Fin 2118) (hj : j.val = d.slot) :
    (extendTrace t d).pivot j = d.pivot := by
  change (if j.val = d.slot then d.pivot else t.pivot (oldIndex d j)) = _
  rw [if_pos hj]

private theorem pivot_off (t : Trace 2256 4096 2117) (d : Delta)
    (j : Fin 2118) (hj : j.val ≠ d.slot) :
    (extendTrace t d).pivot j = t.pivot (oldIndex d j) := by
  change (if j.val = d.slot then d.pivot else t.pivot (oldIndex d j)) = _
  rw [if_neg hj]

private theorem cover_old (t : Trace 2256 4096 2117) (d : Delta)
    (i : Fin 2256) :
    (extendTrace t d).cover i.castSucc = (t.cover i).map (insertIndex d) := by
  change (if h : i.val < 2256 then
    (t.cover ⟨i.val,h⟩).map (insertIndex d) else some (Fin.ofNat 2118 d.slot)) = _
  rw [dif_pos i.isLt]

theorem pivots_of_insert (t : Trace 2256 4096 2117) (d : Delta)
    (hs : d.slot < 2118)
    (hold : ∀ j, checkPivot 2 t j = true)
    (hnew : checkPivot 2 (extendTrace t d) ⟨d.slot,hs⟩ = true) :
    ∀ j, checkPivot 2 (extendTrace t d) j = true := by
  intro j
  by_cases hj : j.val = d.slot
  · have he : j = (⟨d.slot,hs⟩ : Fin 2118) := Fin.ext hj
    rw [he]
    exact hnew
  · rw [← insert_old d hs j hj]
    simp only [checkPivot, select_insert t d hs, pivot_insert t d hs, reduced_old]
    exact hold (oldIndex d j)

theorem cover_of_insert (t : Trace 2256 4096 2117) (d : Delta)
    (hs : d.slot < 2118)
    (hold : ∀ i, checkCover t i = true) :
    ∀ i, checkCover (extendTrace t d) i = true := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have hslot : (Fin.ofNat 2118 d.slot).val = d.slot :=
      Nat.mod_eq_of_lt hs
    have hc : (extendTrace t d).cover (Fin.last 2256) =
        some (Fin.ofNat 2118 d.slot) := by
      rfl
    have hsel : (extendTrace t d).select (Fin.ofNat 2118 d.slot) =
        Fin.last 2256 := by
      change (if (Fin.ofNat 2118 d.slot).val = d.slot then Fin.last 2256
        else (t.select (oldIndex d (Fin.ofNat 2118 d.slot))).castSucc) = _
      rw [if_pos hslot]
    simp only [checkCover, hc, hsel, decide_true]
  · have hj := hold j
    cases h : t.cover j with
    | none =>
      simpa only [checkCover, cover_old, h, Option.map_none, reduced_old] using hj
    | some k =>
      have he : t.select k = j := by
        simpa only [checkCover, h, decide_eq_true_eq] using hj
      simp only [checkCover, cover_old, h, Option.map_some, select_insert t d hs,
        he, decide_true]

/-- All old-old comparisons follow from the already established strict
order; only the two neighbours of the inserted pivot are new. -/
theorem order_of_insert (t : Trace 2256 4096 2117) (d : Delta)
    (hs0 : 0 < d.slot) (hs1 : d.slot < 2117)
    (hold : ∀ i : Fin 2116, checkOrder t i = true)
    (hleft : d.pivot < t.pivot (Fin.ofNat 2117 (d.slot-1)))
    (hright : t.pivot (Fin.ofNat 2117 d.slot) < d.pivot) :
    ∀ i : Fin 2117, checkOrder (extendTrace t d) i = true := by
  have hs : d.slot < 2118 := by omega
  have hstrict := order_of_checks t hold
  intro i
  have hi := i.isLt
  have ha : i.castSucc.val = i.val := rfl
  have hb : i.succ.val = i.val+1 := rfl
  unfold checkOrder
  apply decide_eq_true
  by_cases hA : i.castSucc.val = d.slot
  · have hB : i.succ.val ≠ d.slot := by omega
    rw [pivot_at t d _ hA, pivot_off t d _ hB]
    have he : oldIndex d i.succ = Fin.ofNat 2117 d.slot := by
      apply Fin.ext
      rw [old_val d hs _ hB]
      change (if i.succ.val < d.slot then i.succ.val else i.succ.val-1) =
        d.slot % 2117
      rw [Nat.mod_eq_of_lt hs1, if_neg (by omega)]
      omega
    rw [he]
    exact hright
  · by_cases hB : i.succ.val = d.slot
    · rw [pivot_at t d _ hB, pivot_off t d _ hA]
      have he : oldIndex d i.castSucc = Fin.ofNat 2117 (d.slot-1) := by
        apply Fin.ext
        rw [old_val d hs _ hA]
        change (if i.castSucc.val < d.slot then i.castSucc.val else i.castSucc.val-1) =
          (d.slot-1) % 2117
        rw [Nat.mod_eq_of_lt (by omega : d.slot-1 < 2117), if_pos (by omega)]
        omega
      rw [he]
      exact hleft
    · rw [pivot_off t d _ hA, pivot_off t d _ hB]
      apply hstrict
      change (oldIndex d i.castSucc).val < (oldIndex d i.succ).val
      rw [old_val d hs _ hA, old_val d hs _ hB]
      split_ifs <;> omega

end Brent.Paper2.BinaryLiftWitness
