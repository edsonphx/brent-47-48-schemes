import Brent.Paper2.CoreData.RankAudit

namespace Brent.Paper2.ActualCore.RankAudit
open Brent.PackedRank

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem steps_block0 : ∀ i : Fin 64,
    checkStep 3 (original candidate) candidateTrace (Fin.ofNat 384 (0+i.val)) = true := by decide +kernel

private theorem steps_block1 : ∀ i : Fin 64,
    checkStep 3 (original candidate) candidateTrace (Fin.ofNat 384 (64+i.val)) = true := by decide +kernel

private theorem steps_block2 : ∀ i : Fin 64,
    checkStep 3 (original candidate) candidateTrace (Fin.ofNat 384 (128+i.val)) = true := by decide +kernel

private theorem steps_block3 : ∀ i : Fin 64,
    checkStep 3 (original candidate) candidateTrace (Fin.ofNat 384 (192+i.val)) = true := by decide +kernel

private theorem steps_block4 : ∀ i : Fin 64,
    checkStep 3 (original candidate) candidateTrace (Fin.ofNat 384 (256+i.val)) = true := by decide +kernel

private theorem steps_block5 : ∀ i : Fin 64,
    checkStep 3 (original candidate) candidateTrace (Fin.ofNat 384 (320+i.val)) = true := by decide +kernel

theorem candidate_steps : ∀ i : Fin 384,
    checkStep 3 (original candidate) candidateTrace i = true := by
  apply RankWitness.all_of_blocks _ 6 (by decide)
  intro b
  fin_cases b
  · exact steps_block0
  · exact steps_block1
  · exact steps_block2
  · exact steps_block3
  · exact steps_block4
  · exact steps_block5

private theorem pivots_block0 : ∀ i : Fin 64,
    checkPivot 3 candidateTrace (Fin.ofNat 348 (0+i.val)) = true := by decide +kernel

private theorem pivots_block1 : ∀ i : Fin 64,
    checkPivot 3 candidateTrace (Fin.ofNat 348 (64+i.val)) = true := by decide +kernel

private theorem pivots_block2 : ∀ i : Fin 64,
    checkPivot 3 candidateTrace (Fin.ofNat 348 (128+i.val)) = true := by decide +kernel

private theorem pivots_block3 : ∀ i : Fin 64,
    checkPivot 3 candidateTrace (Fin.ofNat 348 (192+i.val)) = true := by decide +kernel

private theorem pivots_block4 : ∀ i : Fin 64,
    checkPivot 3 candidateTrace (Fin.ofNat 348 (256+i.val)) = true := by decide +kernel

private theorem pivots_block5 : ∀ i : Fin 64,
    checkPivot 3 candidateTrace (Fin.ofNat 348 (320+i.val)) = true := by decide +kernel

theorem candidate_pivots : ∀ i : Fin 348,
    checkPivot 3 candidateTrace i = true := by
  apply RankWitness.all_of_blocks _ 6 (by decide)
  intro b
  fin_cases b
  · exact pivots_block0
  · exact pivots_block1
  · exact pivots_block2
  · exact pivots_block3
  · exact pivots_block4
  · exact pivots_block5

private theorem cover_block0 : ∀ i : Fin 64,
    checkCover candidateTrace (Fin.ofNat 384 (0+i.val)) = true := by decide +kernel

private theorem cover_block1 : ∀ i : Fin 64,
    checkCover candidateTrace (Fin.ofNat 384 (64+i.val)) = true := by decide +kernel

private theorem cover_block2 : ∀ i : Fin 64,
    checkCover candidateTrace (Fin.ofNat 384 (128+i.val)) = true := by decide +kernel

private theorem cover_block3 : ∀ i : Fin 64,
    checkCover candidateTrace (Fin.ofNat 384 (192+i.val)) = true := by decide +kernel

private theorem cover_block4 : ∀ i : Fin 64,
    checkCover candidateTrace (Fin.ofNat 384 (256+i.val)) = true := by decide +kernel

private theorem cover_block5 : ∀ i : Fin 64,
    checkCover candidateTrace (Fin.ofNat 384 (320+i.val)) = true := by decide +kernel

theorem candidate_cover : ∀ i : Fin 384,
    checkCover candidateTrace i = true := by
  apply RankWitness.all_of_blocks _ 6 (by decide)
  intro b
  fin_cases b
  · exact cover_block0
  · exact cover_block1
  · exact cover_block2
  · exact cover_block3
  · exact cover_block4
  · exact cover_block5

private theorem order_block0 : ∀ i : Fin 64,
    checkOrder candidateTrace (Fin.ofNat 347 (0+i.val)) = true := by decide +kernel

private theorem order_block1 : ∀ i : Fin 64,
    checkOrder candidateTrace (Fin.ofNat 347 (64+i.val)) = true := by decide +kernel

private theorem order_block2 : ∀ i : Fin 64,
    checkOrder candidateTrace (Fin.ofNat 347 (128+i.val)) = true := by decide +kernel

private theorem order_block3 : ∀ i : Fin 64,
    checkOrder candidateTrace (Fin.ofNat 347 (192+i.val)) = true := by decide +kernel

private theorem order_block4 : ∀ i : Fin 64,
    checkOrder candidateTrace (Fin.ofNat 347 (256+i.val)) = true := by decide +kernel

private theorem order_block5 : ∀ i : Fin 64,
    checkOrder candidateTrace (Fin.ofNat 347 (320+i.val)) = true := by decide +kernel

theorem candidate_order : ∀ i : Fin 347,
    checkOrder candidateTrace i = true := by
  apply RankWitness.all_of_blocks _ 6 (by decide)
  intro b
  fin_cases b
  · exact order_block0
  · exact order_block1
  · exact order_block2
  · exact order_block3
  · exact order_block4
  · exact order_block5

theorem candidate_rank_mod3 :
    Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (Set.range
      (fun c : Fin 384 => fun e : Fin 512 =>
        (jacEntry candidate c e : ZMod 3)))) = 348 := by
  have h := rank_of_checks (p:=3) (by decide) (Equiv.refl (Fin 512))
    (original candidate) candidateTrace candidate_steps candidate_pivots
    candidate_cover (order_of_checks _ candidate_order)
  have he : (fun c : Fin 384 => SparseRow.decode (K:=ZMod 3)
      (fun e : Fin 512 => ((Equiv.refl (Fin 512)) e).val)
        (original candidate c)) =
      fun c e => (jacEntry candidate c e : ZMod 3) := by
    funext c e
    simp [SparseRow.decode,original_entry]
  rw [he] at h
  exact h

/-- The repaired actual mark has the certified fixed-target modular rank. -/
theorem corrected_rank_mod3 :
    Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (Set.range
      (fun c : Fin 384 => fun e : Fin 512 =>
        (jacEntry (fun s m i => (ActualCore.markFactor (s,m,i)).num) c e : ZMod 3)))) = 348 :=
  candidate_rank_mod3

end Brent.Paper2.ActualCore.RankAudit
