import Brent.Paper2.CoreData.RankAudit

namespace Brent.Paper2.ActualCore.RankAudit
open Brent.PackedRank

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem steps_block0 : ∀ i : Fin 64,
    checkStep 3 (original raw) rawTrace (Fin.ofNat 384 (0+i.val)) = true := by decide +kernel

private theorem steps_block1 : ∀ i : Fin 64,
    checkStep 3 (original raw) rawTrace (Fin.ofNat 384 (64+i.val)) = true := by decide +kernel

private theorem steps_block2 : ∀ i : Fin 64,
    checkStep 3 (original raw) rawTrace (Fin.ofNat 384 (128+i.val)) = true := by decide +kernel

private theorem steps_block3 : ∀ i : Fin 64,
    checkStep 3 (original raw) rawTrace (Fin.ofNat 384 (192+i.val)) = true := by decide +kernel

private theorem steps_block4 : ∀ i : Fin 64,
    checkStep 3 (original raw) rawTrace (Fin.ofNat 384 (256+i.val)) = true := by decide +kernel

private theorem steps_block5 : ∀ i : Fin 64,
    checkStep 3 (original raw) rawTrace (Fin.ofNat 384 (320+i.val)) = true := by decide +kernel

theorem raw_steps : ∀ i : Fin 384,
    checkStep 3 (original raw) rawTrace i = true := by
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
    checkPivot 3 rawTrace (Fin.ofNat 350 (0+i.val)) = true := by decide +kernel

private theorem pivots_block1 : ∀ i : Fin 64,
    checkPivot 3 rawTrace (Fin.ofNat 350 (64+i.val)) = true := by decide +kernel

private theorem pivots_block2 : ∀ i : Fin 64,
    checkPivot 3 rawTrace (Fin.ofNat 350 (128+i.val)) = true := by decide +kernel

private theorem pivots_block3 : ∀ i : Fin 64,
    checkPivot 3 rawTrace (Fin.ofNat 350 (192+i.val)) = true := by decide +kernel

private theorem pivots_block4 : ∀ i : Fin 64,
    checkPivot 3 rawTrace (Fin.ofNat 350 (256+i.val)) = true := by decide +kernel

private theorem pivots_block5 : ∀ i : Fin 64,
    checkPivot 3 rawTrace (Fin.ofNat 350 (320+i.val)) = true := by decide +kernel

theorem raw_pivots : ∀ i : Fin 350,
    checkPivot 3 rawTrace i = true := by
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
    checkCover rawTrace (Fin.ofNat 384 (0+i.val)) = true := by decide +kernel

private theorem cover_block1 : ∀ i : Fin 64,
    checkCover rawTrace (Fin.ofNat 384 (64+i.val)) = true := by decide +kernel

private theorem cover_block2 : ∀ i : Fin 64,
    checkCover rawTrace (Fin.ofNat 384 (128+i.val)) = true := by decide +kernel

private theorem cover_block3 : ∀ i : Fin 64,
    checkCover rawTrace (Fin.ofNat 384 (192+i.val)) = true := by decide +kernel

private theorem cover_block4 : ∀ i : Fin 64,
    checkCover rawTrace (Fin.ofNat 384 (256+i.val)) = true := by decide +kernel

private theorem cover_block5 : ∀ i : Fin 64,
    checkCover rawTrace (Fin.ofNat 384 (320+i.val)) = true := by decide +kernel

theorem raw_cover : ∀ i : Fin 384,
    checkCover rawTrace i = true := by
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
    checkOrder rawTrace (Fin.ofNat 349 (0+i.val)) = true := by decide +kernel

private theorem order_block1 : ∀ i : Fin 64,
    checkOrder rawTrace (Fin.ofNat 349 (64+i.val)) = true := by decide +kernel

private theorem order_block2 : ∀ i : Fin 64,
    checkOrder rawTrace (Fin.ofNat 349 (128+i.val)) = true := by decide +kernel

private theorem order_block3 : ∀ i : Fin 64,
    checkOrder rawTrace (Fin.ofNat 349 (192+i.val)) = true := by decide +kernel

private theorem order_block4 : ∀ i : Fin 64,
    checkOrder rawTrace (Fin.ofNat 349 (256+i.val)) = true := by decide +kernel

private theorem order_block5 : ∀ i : Fin 64,
    checkOrder rawTrace (Fin.ofNat 349 (320+i.val)) = true := by decide +kernel

theorem raw_order : ∀ i : Fin 349,
    checkOrder rawTrace i = true := by
  apply RankWitness.all_of_blocks _ 6 (by decide)
  intro b
  fin_cases b
  · exact order_block0
  · exact order_block1
  · exact order_block2
  · exact order_block3
  · exact order_block4
  · exact order_block5

theorem raw_rank_mod3 :
    Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (Set.range
      (fun c : Fin 384 => fun e : Fin 512 =>
        (jacEntry raw c e : ZMod 3)))) = 350 := by
  have h := rank_of_checks (p:=3) (by decide) (Equiv.refl (Fin 512))
    (original raw) rawTrace raw_steps raw_pivots
    raw_cover (order_of_checks _ raw_order)
  have he : (fun c : Fin 384 => SparseRow.decode (K:=ZMod 3)
      (fun e : Fin 512 => ((Equiv.refl (Fin 512)) e).val)
        (original raw c)) =
      fun c e => (jacEntry raw c e : ZMod 3) := by
    funext c e
    simp [SparseRow.decode,original_entry]
  rw [he] at h
  exact h

end Brent.Paper2.ActualCore.RankAudit
