import Brent.Paper2.RestrictedTangents.Transverse.RankSoundness
import Brent.Paper2.RestrictedTangents.Transverse.QuarterData

namespace Brent.Paper2.RestrictedTangents.Transverse.Quarter
open Brent.PackedRank Brent.Paper2.RankWitness
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def M : Minor := projected (1/4 : Rat) directions columns

private theorem block_0 : ∀ j : Fin 8,
    rowCheck M trace (Fin.ofNat 147 (0+j.val)) = true := by decide +kernel

private theorem block_1 : ∀ j : Fin 8,
    rowCheck M trace (Fin.ofNat 147 (8+j.val)) = true := by decide +kernel

private theorem block_2 : ∀ j : Fin 8,
    rowCheck M trace (Fin.ofNat 147 (16+j.val)) = true := by decide +kernel

private theorem block_3 : ∀ j : Fin 8,
    rowCheck M trace (Fin.ofNat 147 (24+j.val)) = true := by decide +kernel

private theorem block_4 : ∀ j : Fin 8,
    rowCheck M trace (Fin.ofNat 147 (32+j.val)) = true := by decide +kernel

private theorem block_5 : ∀ j : Fin 8,
    rowCheck M trace (Fin.ofNat 147 (40+j.val)) = true := by decide +kernel

private theorem block_6 : ∀ j : Fin 8,
    rowCheck M trace (Fin.ofNat 147 (48+j.val)) = true := by decide +kernel

private theorem block_7 : ∀ j : Fin 8,
    rowCheck M trace (Fin.ofNat 147 (56+j.val)) = true := by decide +kernel

private theorem block_8 : ∀ j : Fin 8,
    rowCheck M trace (Fin.ofNat 147 (64+j.val)) = true := by decide +kernel

private theorem block_9 : ∀ j : Fin 8,
    rowCheck M trace (Fin.ofNat 147 (72+j.val)) = true := by decide +kernel

private theorem block_10 : ∀ j : Fin 8,
    rowCheck M trace (Fin.ofNat 147 (80+j.val)) = true := by decide +kernel

private theorem block_11 : ∀ j : Fin 8,
    rowCheck M trace (Fin.ofNat 147 (88+j.val)) = true := by decide +kernel

private theorem block_12 : ∀ j : Fin 8,
    rowCheck M trace (Fin.ofNat 147 (96+j.val)) = true := by decide +kernel

private theorem block_13 : ∀ j : Fin 8,
    rowCheck M trace (Fin.ofNat 147 (104+j.val)) = true := by decide +kernel

private theorem block_14 : ∀ j : Fin 8,
    rowCheck M trace (Fin.ofNat 147 (112+j.val)) = true := by decide +kernel

private theorem block_15 : ∀ j : Fin 8,
    rowCheck M trace (Fin.ofNat 147 (120+j.val)) = true := by decide +kernel

private theorem block_16 : ∀ j : Fin 8,
    rowCheck M trace (Fin.ofNat 147 (128+j.val)) = true := by decide +kernel

private theorem block_17 : ∀ j : Fin 8,
    rowCheck M trace (Fin.ofNat 147 (136+j.val)) = true := by decide +kernel

/-- Only three new rows remain. Reuse the first block for the five
wrapped indices instead of repeating their elimination replay. -/
private theorem block_18_tail : ∀ j : Fin 3,
    rowCheck M trace (Fin.ofNat 147 (144+j.val)) = true := by decide +kernel

private theorem block_18 : ∀ j : Fin 8,
    rowCheck M trace (Fin.ofNat 147 (144+j.val)) = true := by
  intro j
  fin_cases j
  · exact block_18_tail 0
  · exact block_18_tail 1
  · exact block_18_tail 2
  · exact block_0 0
  · exact block_0 1
  · exact block_0 2
  · exact block_0 3
  · exact block_0 4

theorem row_checks : ∀ i, rowCheck M trace i = true := by
  apply all_of_blocks8 _ 19 (by decide)
  intro k
  fin_cases k
  · exact block_0
  · exact block_1
  · exact block_2
  · exact block_3
  · exact block_4
  · exact block_5
  · exact block_6
  · exact block_7
  · exact block_8
  · exact block_9
  · exact block_10
  · exact block_11
  · exact block_12
  · exact block_13
  · exact block_14
  · exact block_15
  · exact block_16
  · exact block_17
  · exact block_18

theorem pivot_checks : ∀ i, checkPivot 3 trace i = true := by decide +kernel
theorem cover_checks : ∀ i, checkCover trace i = true := by decide +kernel
theorem order_checks : ∀ i, checkOrder trace i = true := by decide +kernel

theorem minor_nonzero : M.det ≠ 0 :=
  rational_det M trace row_checks pivot_checks cover_checks order_checks

theorem combined_independent : LinearIndependent Rat (rows (1/4 : Rat) directions) :=
  source_independent (1/4 : Rat) directions columns minor_nonzero

theorem rank_known : Module.finrank Rat
    (Submodule.span Rat (Set.range (first146 (1/4 : Rat) directions))) = 146 :=
  rank146 (1/4 : Rat) directions combined_independent

theorem rank_enlarged : Module.finrank Rat
    (Submodule.span Rat (Set.range (rows (1/4 : Rat) directions))) = 147 :=
  rank147 (1/4 : Rat) directions combined_independent

theorem external_outside : (External.variation (1/4 : Rat)).coordinates ∉
    Submodule.span Rat (Set.range (first146 (1/4 : Rat) directions)) :=
  outside_first146 (1/4 : Rat) directions combined_independent

end Brent.Paper2.RestrictedTangents.Transverse.Quarter

#print axioms Brent.Paper2.RestrictedTangents.Transverse.Quarter.rank_known
#print axioms Brent.Paper2.RestrictedTangents.Transverse.Quarter.rank_enlarged
#print axioms Brent.Paper2.RestrictedTangents.Transverse.Quarter.external_outside
