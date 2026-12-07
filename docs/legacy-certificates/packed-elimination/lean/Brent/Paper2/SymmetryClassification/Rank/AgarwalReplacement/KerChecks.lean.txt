import Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.KerSteps.B0

namespace Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.KerCert
open Brent.PackedRank
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem steps : ∀ i : Fin 151, checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.kerOriginal trace i = true := by
  apply RankWitness.all_of_blocks _ 3 (by decide)
  intro b
  fin_cases b
  · exact step_block_0
  · exact step_block_1
  · exact step_block_2

private theorem pivot_checks_0 : ∀ j : Fin 64,
    checkPivot 3 trace (Fin.ofNat 151 (0+j.val)) = true := by decide +kernel

private theorem pivot_checks_1 : ∀ j : Fin 64,
    checkPivot 3 trace (Fin.ofNat 151 (64+j.val)) = true := by decide +kernel

private theorem pivot_checks_2 : ∀ j : Fin 64,
    checkPivot 3 trace (Fin.ofNat 151 (128+j.val)) = true := by decide +kernel

theorem pivot_checks : ∀ i : Fin 151, checkPivot 3 trace i = true := by
  apply RankWitness.all_of_blocks _ 3 (by decide)
  intro b
  fin_cases b
  · exact pivot_checks_0
  · exact pivot_checks_1
  · exact pivot_checks_2

private theorem cover_checks_0 : ∀ j : Fin 64,
    checkCover trace (Fin.ofNat 151 (0+j.val)) = true := by decide +kernel

private theorem cover_checks_1 : ∀ j : Fin 64,
    checkCover trace (Fin.ofNat 151 (64+j.val)) = true := by decide +kernel

private theorem cover_checks_2 : ∀ j : Fin 64,
    checkCover trace (Fin.ofNat 151 (128+j.val)) = true := by decide +kernel

theorem cover_checks : ∀ i : Fin 151, checkCover trace i = true := by
  apply RankWitness.all_of_blocks _ 3 (by decide)
  intro b
  fin_cases b
  · exact cover_checks_0
  · exact cover_checks_1
  · exact cover_checks_2

private theorem order_checks_0 : ∀ j : Fin 64,
    checkOrder trace (Fin.ofNat 150 (0+j.val)) = true := by decide +kernel

private theorem order_checks_1 : ∀ j : Fin 64,
    checkOrder trace (Fin.ofNat 150 (64+j.val)) = true := by decide +kernel

private theorem order_checks_2 : ∀ j : Fin 64,
    checkOrder trace (Fin.ofNat 150 (128+j.val)) = true := by decide +kernel

theorem order_checks : ∀ i : Fin 150, checkOrder trace i = true := by
  apply RankWitness.all_of_blocks _ 3 (by decide)
  intro b
  fin_cases b
  · exact order_checks_0
  · exact order_checks_1
  · exact order_checks_2

end Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.KerCert
