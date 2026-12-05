import Brent.Paper2.Rank.Base
import Brent.Paper2.Rank.CheckBlocks

namespace Brent.Paper2
open Brent.PackedRank
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem block0_0 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (0+j.val)) = true := by decide +kernel

private theorem block0_1 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (8+j.val)) = true := by decide +kernel

private theorem block0_2 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (16+j.val)) = true := by decide +kernel

private theorem block0_3 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (24+j.val)) = true := by decide +kernel

private theorem block0_4 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (32+j.val)) = true := by decide +kernel

private theorem block0_5 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (40+j.val)) = true := by decide +kernel

private theorem block0_6 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (48+j.val)) = true := by decide +kernel

private theorem block0_7 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (56+j.val)) = true := by decide +kernel

private theorem block0 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (0+j.val)) = true := by
  apply RankWitness.all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k
  · intro j
    have hj : (Fin.ofNat 64 (0+j.val)).val = 0+j.val := by
      change (0+j.val) % 64 = 0+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block0_0 j
  · intro j
    have hj : (Fin.ofNat 64 (8+j.val)).val = 8+j.val := by
      change (8+j.val) % 64 = 8+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block0_1 j
  · intro j
    have hj : (Fin.ofNat 64 (16+j.val)).val = 16+j.val := by
      change (16+j.val) % 64 = 16+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block0_2 j
  · intro j
    have hj : (Fin.ofNat 64 (24+j.val)).val = 24+j.val := by
      change (24+j.val) % 64 = 24+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block0_3 j
  · intro j
    have hj : (Fin.ofNat 64 (32+j.val)).val = 32+j.val := by
      change (32+j.val) % 64 = 32+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block0_4 j
  · intro j
    have hj : (Fin.ofNat 64 (40+j.val)).val = 40+j.val := by
      change (40+j.val) % 64 = 40+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block0_5 j
  · intro j
    have hj : (Fin.ofNat 64 (48+j.val)).val = 48+j.val := by
      change (48+j.val) % 64 = 48+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block0_6 j
  · intro j
    have hj : (Fin.ofNat 64 (56+j.val)).val = 56+j.val := by
      change (56+j.val) % 64 = 56+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block0_7 j

private theorem block1_0 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (64+j.val)) = true := by decide +kernel

private theorem block1_1 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (72+j.val)) = true := by decide +kernel

private theorem block1_2 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (80+j.val)) = true := by decide +kernel

private theorem block1_3 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (88+j.val)) = true := by decide +kernel

private theorem block1_4 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (96+j.val)) = true := by decide +kernel

private theorem block1_5 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (104+j.val)) = true := by decide +kernel

private theorem block1_6 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (112+j.val)) = true := by decide +kernel

private theorem block1_7 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (120+j.val)) = true := by decide +kernel

private theorem block1 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (64+j.val)) = true := by
  apply RankWitness.all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k
  · intro j
    have hj : (Fin.ofNat 64 (0+j.val)).val = 0+j.val := by
      change (0+j.val) % 64 = 0+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block1_0 j
  · intro j
    have hj : (Fin.ofNat 64 (8+j.val)).val = 8+j.val := by
      change (8+j.val) % 64 = 8+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block1_1 j
  · intro j
    have hj : (Fin.ofNat 64 (16+j.val)).val = 16+j.val := by
      change (16+j.val) % 64 = 16+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block1_2 j
  · intro j
    have hj : (Fin.ofNat 64 (24+j.val)).val = 24+j.val := by
      change (24+j.val) % 64 = 24+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block1_3 j
  · intro j
    have hj : (Fin.ofNat 64 (32+j.val)).val = 32+j.val := by
      change (32+j.val) % 64 = 32+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block1_4 j
  · intro j
    have hj : (Fin.ofNat 64 (40+j.val)).val = 40+j.val := by
      change (40+j.val) % 64 = 40+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block1_5 j
  · intro j
    have hj : (Fin.ofNat 64 (48+j.val)).val = 48+j.val := by
      change (48+j.val) % 64 = 48+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block1_6 j
  · intro j
    have hj : (Fin.ofNat 64 (56+j.val)).val = 56+j.val := by
      change (56+j.val) % 64 = 56+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block1_7 j

private theorem block2_0 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (128+j.val)) = true := by decide +kernel

private theorem block2_1 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (136+j.val)) = true := by decide +kernel

private theorem block2_2 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (144+j.val)) = true := by decide +kernel

private theorem block2_3 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (152+j.val)) = true := by decide +kernel

private theorem block2_4 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (160+j.val)) = true := by decide +kernel

private theorem block2_5 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (168+j.val)) = true := by decide +kernel

private theorem block2_6 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (176+j.val)) = true := by decide +kernel

private theorem block2_7 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (184+j.val)) = true := by decide +kernel

private theorem block2 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (128+j.val)) = true := by
  apply RankWitness.all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k
  · intro j
    have hj : (Fin.ofNat 64 (0+j.val)).val = 0+j.val := by
      change (0+j.val) % 64 = 0+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block2_0 j
  · intro j
    have hj : (Fin.ofNat 64 (8+j.val)).val = 8+j.val := by
      change (8+j.val) % 64 = 8+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block2_1 j
  · intro j
    have hj : (Fin.ofNat 64 (16+j.val)).val = 16+j.val := by
      change (16+j.val) % 64 = 16+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block2_2 j
  · intro j
    have hj : (Fin.ofNat 64 (24+j.val)).val = 24+j.val := by
      change (24+j.val) % 64 = 24+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block2_3 j
  · intro j
    have hj : (Fin.ofNat 64 (32+j.val)).val = 32+j.val := by
      change (32+j.val) % 64 = 32+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block2_4 j
  · intro j
    have hj : (Fin.ofNat 64 (40+j.val)).val = 40+j.val := by
      change (40+j.val) % 64 = 40+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block2_5 j
  · intro j
    have hj : (Fin.ofNat 64 (48+j.val)).val = 48+j.val := by
      change (48+j.val) % 64 = 48+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block2_6 j
  · intro j
    have hj : (Fin.ofNat 64 (56+j.val)).val = 56+j.val := by
      change (56+j.val) % 64 = 56+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block2_7 j

private theorem block3_0 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (192+j.val)) = true := by decide +kernel

private theorem block3_1 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (200+j.val)) = true := by decide +kernel

private theorem block3_2 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (208+j.val)) = true := by decide +kernel

private theorem block3_3 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (216+j.val)) = true := by decide +kernel

private theorem block3_4 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (224+j.val)) = true := by decide +kernel

private theorem block3_5 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (232+j.val)) = true := by decide +kernel

private theorem block3_6 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (240+j.val)) = true := by decide +kernel

private theorem block3_7 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (248+j.val)) = true := by decide +kernel

private theorem block3 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (192+j.val)) = true := by
  apply RankWitness.all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k
  · intro j
    have hj : (Fin.ofNat 64 (0+j.val)).val = 0+j.val := by
      change (0+j.val) % 64 = 0+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block3_0 j
  · intro j
    have hj : (Fin.ofNat 64 (8+j.val)).val = 8+j.val := by
      change (8+j.val) % 64 = 8+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block3_1 j
  · intro j
    have hj : (Fin.ofNat 64 (16+j.val)).val = 16+j.val := by
      change (16+j.val) % 64 = 16+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block3_2 j
  · intro j
    have hj : (Fin.ofNat 64 (24+j.val)).val = 24+j.val := by
      change (24+j.val) % 64 = 24+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block3_3 j
  · intro j
    have hj : (Fin.ofNat 64 (32+j.val)).val = 32+j.val := by
      change (32+j.val) % 64 = 32+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block3_4 j
  · intro j
    have hj : (Fin.ofNat 64 (40+j.val)).val = 40+j.val := by
      change (40+j.val) % 64 = 40+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block3_5 j
  · intro j
    have hj : (Fin.ofNat 64 (48+j.val)).val = 48+j.val := by
      change (48+j.val) % 64 = 48+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block3_6 j
  · intro j
    have hj : (Fin.ofNat 64 (56+j.val)).val = 56+j.val := by
      change (56+j.val) % 64 = 56+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block3_7 j

private theorem block4_0 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (256+j.val)) = true := by decide +kernel

private theorem block4_1 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (264+j.val)) = true := by decide +kernel

private theorem block4_2 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (272+j.val)) = true := by decide +kernel

private theorem block4_3 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (280+j.val)) = true := by decide +kernel

private theorem block4_4 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (288+j.val)) = true := by decide +kernel

private theorem block4_5 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (296+j.val)) = true := by decide +kernel

private theorem block4_6 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (304+j.val)) = true := by decide +kernel

private theorem block4_7 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (312+j.val)) = true := by decide +kernel

private theorem block4 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (256+j.val)) = true := by
  apply RankWitness.all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k
  · intro j
    have hj : (Fin.ofNat 64 (0+j.val)).val = 0+j.val := by
      change (0+j.val) % 64 = 0+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block4_0 j
  · intro j
    have hj : (Fin.ofNat 64 (8+j.val)).val = 8+j.val := by
      change (8+j.val) % 64 = 8+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block4_1 j
  · intro j
    have hj : (Fin.ofNat 64 (16+j.val)).val = 16+j.val := by
      change (16+j.val) % 64 = 16+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block4_2 j
  · intro j
    have hj : (Fin.ofNat 64 (24+j.val)).val = 24+j.val := by
      change (24+j.val) % 64 = 24+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block4_3 j
  · intro j
    have hj : (Fin.ofNat 64 (32+j.val)).val = 32+j.val := by
      change (32+j.val) % 64 = 32+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block4_4 j
  · intro j
    have hj : (Fin.ofNat 64 (40+j.val)).val = 40+j.val := by
      change (40+j.val) % 64 = 40+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block4_5 j
  · intro j
    have hj : (Fin.ofNat 64 (48+j.val)).val = 48+j.val := by
      change (48+j.val) % 64 = 48+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block4_6 j
  · intro j
    have hj : (Fin.ofNat 64 (56+j.val)).val = 56+j.val := by
      change (56+j.val) % 64 = 56+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block4_7 j

private theorem block5_0 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (320+j.val)) = true := by decide +kernel

private theorem block5_1 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (328+j.val)) = true := by decide +kernel

private theorem block5_2 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (336+j.val)) = true := by decide +kernel

private theorem block5_3 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (344+j.val)) = true := by decide +kernel

private theorem block5_4 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (352+j.val)) = true := by decide +kernel

private theorem block5_5 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (360+j.val)) = true := by decide +kernel

private theorem block5_6 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (368+j.val)) = true := by decide +kernel

private theorem block5_7 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (376+j.val)) = true := by decide +kernel

private theorem block5 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (320+j.val)) = true := by
  apply RankWitness.all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k
  · intro j
    have hj : (Fin.ofNat 64 (0+j.val)).val = 0+j.val := by
      change (0+j.val) % 64 = 0+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block5_0 j
  · intro j
    have hj : (Fin.ofNat 64 (8+j.val)).val = 8+j.val := by
      change (8+j.val) % 64 = 8+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block5_1 j
  · intro j
    have hj : (Fin.ofNat 64 (16+j.val)).val = 16+j.val := by
      change (16+j.val) % 64 = 16+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block5_2 j
  · intro j
    have hj : (Fin.ofNat 64 (24+j.val)).val = 24+j.val := by
      change (24+j.val) % 64 = 24+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block5_3 j
  · intro j
    have hj : (Fin.ofNat 64 (32+j.val)).val = 32+j.val := by
      change (32+j.val) % 64 = 32+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block5_4 j
  · intro j
    have hj : (Fin.ofNat 64 (40+j.val)).val = 40+j.val := by
      change (40+j.val) % 64 = 40+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block5_5 j
  · intro j
    have hj : (Fin.ofNat 64 (48+j.val)).val = 48+j.val := by
      change (48+j.val) % 64 = 48+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block5_6 j
  · intro j
    have hj : (Fin.ofNat 64 (56+j.val)).val = 56+j.val := by
      change (56+j.val) % 64 = 56+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block5_7 j

private theorem block6_0 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (384+j.val)) = true := by decide +kernel

private theorem block6_1 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (392+j.val)) = true := by decide +kernel

private theorem block6_2 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (400+j.val)) = true := by decide +kernel

private theorem block6_3 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (408+j.val)) = true := by decide +kernel

private theorem block6_4 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (416+j.val)) = true := by decide +kernel

private theorem block6_5 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (424+j.val)) = true := by decide +kernel

private theorem block6_6 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (432+j.val)) = true := by decide +kernel

private theorem block6_7 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (440+j.val)) = true := by decide +kernel

private theorem block6 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (384+j.val)) = true := by
  apply RankWitness.all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k
  · intro j
    have hj : (Fin.ofNat 64 (0+j.val)).val = 0+j.val := by
      change (0+j.val) % 64 = 0+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block6_0 j
  · intro j
    have hj : (Fin.ofNat 64 (8+j.val)).val = 8+j.val := by
      change (8+j.val) % 64 = 8+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block6_1 j
  · intro j
    have hj : (Fin.ofNat 64 (16+j.val)).val = 16+j.val := by
      change (16+j.val) % 64 = 16+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block6_2 j
  · intro j
    have hj : (Fin.ofNat 64 (24+j.val)).val = 24+j.val := by
      change (24+j.val) % 64 = 24+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block6_3 j
  · intro j
    have hj : (Fin.ofNat 64 (32+j.val)).val = 32+j.val := by
      change (32+j.val) % 64 = 32+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block6_4 j
  · intro j
    have hj : (Fin.ofNat 64 (40+j.val)).val = 40+j.val := by
      change (40+j.val) % 64 = 40+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block6_5 j
  · intro j
    have hj : (Fin.ofNat 64 (48+j.val)).val = 48+j.val := by
      change (48+j.val) % 64 = 48+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block6_6 j
  · intro j
    have hj : (Fin.ofNat 64 (56+j.val)).val = 56+j.val := by
      change (56+j.val) % 64 = 56+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block6_7 j

private theorem block7_0 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (448+j.val)) = true := by decide +kernel

private theorem block7_1 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (456+j.val)) = true := by decide +kernel

private theorem block7_2 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (464+j.val)) = true := by decide +kernel

private theorem block7_3 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (472+j.val)) = true := by decide +kernel

private theorem block7_4 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (480+j.val)) = true := by decide +kernel

private theorem block7_5 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (488+j.val)) = true := by decide +kernel

private theorem block7_6 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (496+j.val)) = true := by decide +kernel

private theorem block7_7 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (504+j.val)) = true := by decide +kernel

private theorem block7 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (448+j.val)) = true := by
  apply RankWitness.all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k
  · intro j
    have hj : (Fin.ofNat 64 (0+j.val)).val = 0+j.val := by
      change (0+j.val) % 64 = 0+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block7_0 j
  · intro j
    have hj : (Fin.ofNat 64 (8+j.val)).val = 8+j.val := by
      change (8+j.val) % 64 = 8+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block7_1 j
  · intro j
    have hj : (Fin.ofNat 64 (16+j.val)).val = 16+j.val := by
      change (16+j.val) % 64 = 16+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block7_2 j
  · intro j
    have hj : (Fin.ofNat 64 (24+j.val)).val = 24+j.val := by
      change (24+j.val) % 64 = 24+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block7_3 j
  · intro j
    have hj : (Fin.ofNat 64 (32+j.val)).val = 32+j.val := by
      change (32+j.val) % 64 = 32+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block7_4 j
  · intro j
    have hj : (Fin.ofNat 64 (40+j.val)).val = 40+j.val := by
      change (40+j.val) % 64 = 40+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block7_5 j
  · intro j
    have hj : (Fin.ofNat 64 (48+j.val)).val = 48+j.val := by
      change (48+j.val) % 64 = 48+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block7_6 j
  · intro j
    have hj : (Fin.ofNat 64 (56+j.val)).val = 56+j.val := by
      change (56+j.val) % 64 = 56+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block7_7 j

private theorem block8_0 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (512+j.val)) = true := by decide +kernel

private theorem block8_1 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (520+j.val)) = true := by decide +kernel

private theorem block8_2 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (528+j.val)) = true := by decide +kernel

private theorem block8_3 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (536+j.val)) = true := by decide +kernel

private theorem block8_4 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (544+j.val)) = true := by decide +kernel

private theorem block8_5 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (552+j.val)) = true := by decide +kernel

private theorem block8_6 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (560+j.val)) = true := by decide +kernel

private theorem block8_7 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (568+j.val)) = true := by decide +kernel

private theorem block8 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (512+j.val)) = true := by
  apply RankWitness.all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k
  · intro j
    have hj : (Fin.ofNat 64 (0+j.val)).val = 0+j.val := by
      change (0+j.val) % 64 = 0+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block8_0 j
  · intro j
    have hj : (Fin.ofNat 64 (8+j.val)).val = 8+j.val := by
      change (8+j.val) % 64 = 8+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block8_1 j
  · intro j
    have hj : (Fin.ofNat 64 (16+j.val)).val = 16+j.val := by
      change (16+j.val) % 64 = 16+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block8_2 j
  · intro j
    have hj : (Fin.ofNat 64 (24+j.val)).val = 24+j.val := by
      change (24+j.val) % 64 = 24+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block8_3 j
  · intro j
    have hj : (Fin.ofNat 64 (32+j.val)).val = 32+j.val := by
      change (32+j.val) % 64 = 32+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block8_4 j
  · intro j
    have hj : (Fin.ofNat 64 (40+j.val)).val = 40+j.val := by
      change (40+j.val) % 64 = 40+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block8_5 j
  · intro j
    have hj : (Fin.ofNat 64 (48+j.val)).val = 48+j.val := by
      change (48+j.val) % 64 = 48+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block8_6 j
  · intro j
    have hj : (Fin.ofNat 64 (56+j.val)).val = 56+j.val := by
      change (56+j.val) % 64 = 56+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block8_7 j

private theorem block9_0 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (576+j.val)) = true := by decide +kernel

private theorem block9_1 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (584+j.val)) = true := by decide +kernel

private theorem block9_2 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (592+j.val)) = true := by decide +kernel

private theorem block9_3 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (600+j.val)) = true := by decide +kernel

private theorem block9_4 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (608+j.val)) = true := by decide +kernel

private theorem block9_5 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (616+j.val)) = true := by decide +kernel

private theorem block9_6 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (624+j.val)) = true := by decide +kernel

private theorem block9_7 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (632+j.val)) = true := by decide +kernel

private theorem block9 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (576+j.val)) = true := by
  apply RankWitness.all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k
  · intro j
    have hj : (Fin.ofNat 64 (0+j.val)).val = 0+j.val := by
      change (0+j.val) % 64 = 0+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block9_0 j
  · intro j
    have hj : (Fin.ofNat 64 (8+j.val)).val = 8+j.val := by
      change (8+j.val) % 64 = 8+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block9_1 j
  · intro j
    have hj : (Fin.ofNat 64 (16+j.val)).val = 16+j.val := by
      change (16+j.val) % 64 = 16+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block9_2 j
  · intro j
    have hj : (Fin.ofNat 64 (24+j.val)).val = 24+j.val := by
      change (24+j.val) % 64 = 24+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block9_3 j
  · intro j
    have hj : (Fin.ofNat 64 (32+j.val)).val = 32+j.val := by
      change (32+j.val) % 64 = 32+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block9_4 j
  · intro j
    have hj : (Fin.ofNat 64 (40+j.val)).val = 40+j.val := by
      change (40+j.val) % 64 = 40+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block9_5 j
  · intro j
    have hj : (Fin.ofNat 64 (48+j.val)).val = 48+j.val := by
      change (48+j.val) % 64 = 48+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block9_6 j
  · intro j
    have hj : (Fin.ofNat 64 (56+j.val)).val = 56+j.val := by
      change (56+j.val) % 64 = 56+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block9_7 j

private theorem block10_0 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (640+j.val)) = true := by decide +kernel

private theorem block10_1 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (648+j.val)) = true := by decide +kernel

private theorem block10_2 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (656+j.val)) = true := by decide +kernel

private theorem block10_3 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (664+j.val)) = true := by decide +kernel

private theorem block10_4 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (672+j.val)) = true := by decide +kernel

private theorem block10_5 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (680+j.val)) = true := by decide +kernel

private theorem block10_6 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (688+j.val)) = true := by decide +kernel

private theorem block10_7 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (696+j.val)) = true := by decide +kernel

private theorem block10 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (640+j.val)) = true := by
  apply RankWitness.all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k
  · intro j
    have hj : (Fin.ofNat 64 (0+j.val)).val = 0+j.val := by
      change (0+j.val) % 64 = 0+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block10_0 j
  · intro j
    have hj : (Fin.ofNat 64 (8+j.val)).val = 8+j.val := by
      change (8+j.val) % 64 = 8+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block10_1 j
  · intro j
    have hj : (Fin.ofNat 64 (16+j.val)).val = 16+j.val := by
      change (16+j.val) % 64 = 16+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block10_2 j
  · intro j
    have hj : (Fin.ofNat 64 (24+j.val)).val = 24+j.val := by
      change (24+j.val) % 64 = 24+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block10_3 j
  · intro j
    have hj : (Fin.ofNat 64 (32+j.val)).val = 32+j.val := by
      change (32+j.val) % 64 = 32+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block10_4 j
  · intro j
    have hj : (Fin.ofNat 64 (40+j.val)).val = 40+j.val := by
      change (40+j.val) % 64 = 40+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block10_5 j
  · intro j
    have hj : (Fin.ofNat 64 (48+j.val)).val = 48+j.val := by
      change (48+j.val) % 64 = 48+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block10_6 j
  · intro j
    have hj : (Fin.ofNat 64 (56+j.val)).val = 56+j.val := by
      change (56+j.val) % 64 = 56+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block10_7 j

private theorem block11_0 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (704+j.val)) = true := by decide +kernel

private theorem block11_1 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (712+j.val)) = true := by decide +kernel

private theorem block11_2 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (720+j.val)) = true := by decide +kernel

private theorem block11_3 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (728+j.val)) = true := by decide +kernel

private theorem block11_4 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (736+j.val)) = true := by decide +kernel

private theorem block11_5 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (744+j.val)) = true := by decide +kernel

private theorem block11_6 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (752+j.val)) = true := by decide +kernel

private theorem block11_7 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (760+j.val)) = true := by decide +kernel

private theorem block11 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (704+j.val)) = true := by
  apply RankWitness.all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k
  · intro j
    have hj : (Fin.ofNat 64 (0+j.val)).val = 0+j.val := by
      change (0+j.val) % 64 = 0+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block11_0 j
  · intro j
    have hj : (Fin.ofNat 64 (8+j.val)).val = 8+j.val := by
      change (8+j.val) % 64 = 8+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block11_1 j
  · intro j
    have hj : (Fin.ofNat 64 (16+j.val)).val = 16+j.val := by
      change (16+j.val) % 64 = 16+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block11_2 j
  · intro j
    have hj : (Fin.ofNat 64 (24+j.val)).val = 24+j.val := by
      change (24+j.val) % 64 = 24+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block11_3 j
  · intro j
    have hj : (Fin.ofNat 64 (32+j.val)).val = 32+j.val := by
      change (32+j.val) % 64 = 32+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block11_4 j
  · intro j
    have hj : (Fin.ofNat 64 (40+j.val)).val = 40+j.val := by
      change (40+j.val) % 64 = 40+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block11_5 j
  · intro j
    have hj : (Fin.ofNat 64 (48+j.val)).val = 48+j.val := by
      change (48+j.val) % 64 = 48+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block11_6 j
  · intro j
    have hj : (Fin.ofNat 64 (56+j.val)).val = 56+j.val := by
      change (56+j.val) % 64 = 56+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block11_7 j

private theorem block12_0 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (768+j.val)) = true := by decide +kernel

private theorem block12_1 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (776+j.val)) = true := by decide +kernel

private theorem block12_2 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (784+j.val)) = true := by decide +kernel

private theorem block12_3 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (792+j.val)) = true := by decide +kernel

private theorem block12_4 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (800+j.val)) = true := by decide +kernel

private theorem block12_5 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (808+j.val)) = true := by decide +kernel

private theorem block12_6 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (816+j.val)) = true := by decide +kernel

private theorem block12_7 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (824+j.val)) = true := by decide +kernel

private theorem block12 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (768+j.val)) = true := by
  apply RankWitness.all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k
  · intro j
    have hj : (Fin.ofNat 64 (0+j.val)).val = 0+j.val := by
      change (0+j.val) % 64 = 0+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block12_0 j
  · intro j
    have hj : (Fin.ofNat 64 (8+j.val)).val = 8+j.val := by
      change (8+j.val) % 64 = 8+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block12_1 j
  · intro j
    have hj : (Fin.ofNat 64 (16+j.val)).val = 16+j.val := by
      change (16+j.val) % 64 = 16+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block12_2 j
  · intro j
    have hj : (Fin.ofNat 64 (24+j.val)).val = 24+j.val := by
      change (24+j.val) % 64 = 24+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block12_3 j
  · intro j
    have hj : (Fin.ofNat 64 (32+j.val)).val = 32+j.val := by
      change (32+j.val) % 64 = 32+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block12_4 j
  · intro j
    have hj : (Fin.ofNat 64 (40+j.val)).val = 40+j.val := by
      change (40+j.val) % 64 = 40+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block12_5 j
  · intro j
    have hj : (Fin.ofNat 64 (48+j.val)).val = 48+j.val := by
      change (48+j.val) % 64 = 48+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block12_6 j
  · intro j
    have hj : (Fin.ofNat 64 (56+j.val)).val = 56+j.val := by
      change (56+j.val) % 64 = 56+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block12_7 j

private theorem block13_0 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (832+j.val)) = true := by decide +kernel

private theorem block13_1 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (840+j.val)) = true := by decide +kernel

private theorem block13_2 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (848+j.val)) = true := by decide +kernel

private theorem block13_3 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (856+j.val)) = true := by decide +kernel

private theorem block13_4 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (864+j.val)) = true := by decide +kernel

private theorem block13_5 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (872+j.val)) = true := by decide +kernel

private theorem block13_6 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (880+j.val)) = true := by decide +kernel

private theorem block13_7 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (888+j.val)) = true := by decide +kernel

private theorem block13 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (832+j.val)) = true := by
  apply RankWitness.all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k
  · intro j
    have hj : (Fin.ofNat 64 (0+j.val)).val = 0+j.val := by
      change (0+j.val) % 64 = 0+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block13_0 j
  · intro j
    have hj : (Fin.ofNat 64 (8+j.val)).val = 8+j.val := by
      change (8+j.val) % 64 = 8+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block13_1 j
  · intro j
    have hj : (Fin.ofNat 64 (16+j.val)).val = 16+j.val := by
      change (16+j.val) % 64 = 16+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block13_2 j
  · intro j
    have hj : (Fin.ofNat 64 (24+j.val)).val = 24+j.val := by
      change (24+j.val) % 64 = 24+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block13_3 j
  · intro j
    have hj : (Fin.ofNat 64 (32+j.val)).val = 32+j.val := by
      change (32+j.val) % 64 = 32+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block13_4 j
  · intro j
    have hj : (Fin.ofNat 64 (40+j.val)).val = 40+j.val := by
      change (40+j.val) % 64 = 40+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block13_5 j
  · intro j
    have hj : (Fin.ofNat 64 (48+j.val)).val = 48+j.val := by
      change (48+j.val) % 64 = 48+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block13_6 j
  · intro j
    have hj : (Fin.ofNat 64 (56+j.val)).val = 56+j.val := by
      change (56+j.val) % 64 = 56+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block13_7 j

private theorem block14_0 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (896+j.val)) = true := by decide +kernel

private theorem block14_1 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (904+j.val)) = true := by decide +kernel

private theorem block14_2 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (912+j.val)) = true := by decide +kernel

private theorem block14_3 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (920+j.val)) = true := by decide +kernel

private theorem block14_4 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (928+j.val)) = true := by decide +kernel

private theorem block14_5 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (936+j.val)) = true := by decide +kernel

private theorem block14_6 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (944+j.val)) = true := by decide +kernel

private theorem block14_7 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (952+j.val)) = true := by decide +kernel

private theorem block14 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (896+j.val)) = true := by
  apply RankWitness.all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k
  · intro j
    have hj : (Fin.ofNat 64 (0+j.val)).val = 0+j.val := by
      change (0+j.val) % 64 = 0+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block14_0 j
  · intro j
    have hj : (Fin.ofNat 64 (8+j.val)).val = 8+j.val := by
      change (8+j.val) % 64 = 8+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block14_1 j
  · intro j
    have hj : (Fin.ofNat 64 (16+j.val)).val = 16+j.val := by
      change (16+j.val) % 64 = 16+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block14_2 j
  · intro j
    have hj : (Fin.ofNat 64 (24+j.val)).val = 24+j.val := by
      change (24+j.val) % 64 = 24+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block14_3 j
  · intro j
    have hj : (Fin.ofNat 64 (32+j.val)).val = 32+j.val := by
      change (32+j.val) % 64 = 32+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block14_4 j
  · intro j
    have hj : (Fin.ofNat 64 (40+j.val)).val = 40+j.val := by
      change (40+j.val) % 64 = 40+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block14_5 j
  · intro j
    have hj : (Fin.ofNat 64 (48+j.val)).val = 48+j.val := by
      change (48+j.val) % 64 = 48+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block14_6 j
  · intro j
    have hj : (Fin.ofNat 64 (56+j.val)).val = 56+j.val := by
      change (56+j.val) % 64 = 56+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block14_7 j

private theorem block15_0 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (960+j.val)) = true := by decide +kernel

private theorem block15_1 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (968+j.val)) = true := by decide +kernel

private theorem block15_2 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (976+j.val)) = true := by decide +kernel

private theorem block15_3 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (984+j.val)) = true := by decide +kernel

private theorem block15_4 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (992+j.val)) = true := by decide +kernel

private theorem block15_5 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1000+j.val)) = true := by decide +kernel

private theorem block15_6 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1008+j.val)) = true := by decide +kernel

private theorem block15_7 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1016+j.val)) = true := by decide +kernel

private theorem block15 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (960+j.val)) = true := by
  apply RankWitness.all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k
  · intro j
    have hj : (Fin.ofNat 64 (0+j.val)).val = 0+j.val := by
      change (0+j.val) % 64 = 0+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block15_0 j
  · intro j
    have hj : (Fin.ofNat 64 (8+j.val)).val = 8+j.val := by
      change (8+j.val) % 64 = 8+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block15_1 j
  · intro j
    have hj : (Fin.ofNat 64 (16+j.val)).val = 16+j.val := by
      change (16+j.val) % 64 = 16+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block15_2 j
  · intro j
    have hj : (Fin.ofNat 64 (24+j.val)).val = 24+j.val := by
      change (24+j.val) % 64 = 24+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block15_3 j
  · intro j
    have hj : (Fin.ofNat 64 (32+j.val)).val = 32+j.val := by
      change (32+j.val) % 64 = 32+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block15_4 j
  · intro j
    have hj : (Fin.ofNat 64 (40+j.val)).val = 40+j.val := by
      change (40+j.val) % 64 = 40+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block15_5 j
  · intro j
    have hj : (Fin.ofNat 64 (48+j.val)).val = 48+j.val := by
      change (48+j.val) % 64 = 48+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block15_6 j
  · intro j
    have hj : (Fin.ofNat 64 (56+j.val)).val = 56+j.val := by
      change (56+j.val) % 64 = 56+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block15_7 j

private theorem block16_0 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1024+j.val)) = true := by decide +kernel

private theorem block16_1 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1032+j.val)) = true := by decide +kernel

private theorem block16_2 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1040+j.val)) = true := by decide +kernel

private theorem block16_3 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1048+j.val)) = true := by decide +kernel

private theorem block16_4 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1056+j.val)) = true := by decide +kernel

private theorem block16_5 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1064+j.val)) = true := by decide +kernel

private theorem block16_6 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1072+j.val)) = true := by decide +kernel

private theorem block16_7 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1080+j.val)) = true := by decide +kernel

private theorem block16 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1024+j.val)) = true := by
  apply RankWitness.all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k
  · intro j
    have hj : (Fin.ofNat 64 (0+j.val)).val = 0+j.val := by
      change (0+j.val) % 64 = 0+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block16_0 j
  · intro j
    have hj : (Fin.ofNat 64 (8+j.val)).val = 8+j.val := by
      change (8+j.val) % 64 = 8+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block16_1 j
  · intro j
    have hj : (Fin.ofNat 64 (16+j.val)).val = 16+j.val := by
      change (16+j.val) % 64 = 16+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block16_2 j
  · intro j
    have hj : (Fin.ofNat 64 (24+j.val)).val = 24+j.val := by
      change (24+j.val) % 64 = 24+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block16_3 j
  · intro j
    have hj : (Fin.ofNat 64 (32+j.val)).val = 32+j.val := by
      change (32+j.val) % 64 = 32+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block16_4 j
  · intro j
    have hj : (Fin.ofNat 64 (40+j.val)).val = 40+j.val := by
      change (40+j.val) % 64 = 40+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block16_5 j
  · intro j
    have hj : (Fin.ofNat 64 (48+j.val)).val = 48+j.val := by
      change (48+j.val) % 64 = 48+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block16_6 j
  · intro j
    have hj : (Fin.ofNat 64 (56+j.val)).val = 56+j.val := by
      change (56+j.val) % 64 = 56+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block16_7 j

private theorem block17_0 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1088+j.val)) = true := by decide +kernel

private theorem block17_1 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1096+j.val)) = true := by decide +kernel

private theorem block17_2 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1104+j.val)) = true := by decide +kernel

private theorem block17_3 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1112+j.val)) = true := by decide +kernel

private theorem block17_4 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1120+j.val)) = true := by decide +kernel

private theorem block17_5 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1128+j.val)) = true := by decide +kernel

private theorem block17_6 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1136+j.val)) = true := by decide +kernel

private theorem block17_7 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1144+j.val)) = true := by decide +kernel

private theorem block17 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1088+j.val)) = true := by
  apply RankWitness.all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k
  · intro j
    have hj : (Fin.ofNat 64 (0+j.val)).val = 0+j.val := by
      change (0+j.val) % 64 = 0+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block17_0 j
  · intro j
    have hj : (Fin.ofNat 64 (8+j.val)).val = 8+j.val := by
      change (8+j.val) % 64 = 8+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block17_1 j
  · intro j
    have hj : (Fin.ofNat 64 (16+j.val)).val = 16+j.val := by
      change (16+j.val) % 64 = 16+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block17_2 j
  · intro j
    have hj : (Fin.ofNat 64 (24+j.val)).val = 24+j.val := by
      change (24+j.val) % 64 = 24+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block17_3 j
  · intro j
    have hj : (Fin.ofNat 64 (32+j.val)).val = 32+j.val := by
      change (32+j.val) % 64 = 32+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block17_4 j
  · intro j
    have hj : (Fin.ofNat 64 (40+j.val)).val = 40+j.val := by
      change (40+j.val) % 64 = 40+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block17_5 j
  · intro j
    have hj : (Fin.ofNat 64 (48+j.val)).val = 48+j.val := by
      change (48+j.val) % 64 = 48+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block17_6 j
  · intro j
    have hj : (Fin.ofNat 64 (56+j.val)).val = 56+j.val := by
      change (56+j.val) % 64 = 56+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block17_7 j

private theorem block18_0 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1152+j.val)) = true := by decide +kernel

private theorem block18_1 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1160+j.val)) = true := by decide +kernel

private theorem block18_2 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1168+j.val)) = true := by decide +kernel

private theorem block18_3 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1176+j.val)) = true := by decide +kernel

private theorem block18_4 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1184+j.val)) = true := by decide +kernel

private theorem block18_5 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1192+j.val)) = true := by decide +kernel

private theorem block18_6 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1200+j.val)) = true := by decide +kernel

private theorem block18_7 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1208+j.val)) = true := by decide +kernel

private theorem block18 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1152+j.val)) = true := by
  apply RankWitness.all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k
  · intro j
    have hj : (Fin.ofNat 64 (0+j.val)).val = 0+j.val := by
      change (0+j.val) % 64 = 0+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block18_0 j
  · intro j
    have hj : (Fin.ofNat 64 (8+j.val)).val = 8+j.val := by
      change (8+j.val) % 64 = 8+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block18_1 j
  · intro j
    have hj : (Fin.ofNat 64 (16+j.val)).val = 16+j.val := by
      change (16+j.val) % 64 = 16+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block18_2 j
  · intro j
    have hj : (Fin.ofNat 64 (24+j.val)).val = 24+j.val := by
      change (24+j.val) % 64 = 24+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block18_3 j
  · intro j
    have hj : (Fin.ofNat 64 (32+j.val)).val = 32+j.val := by
      change (32+j.val) % 64 = 32+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block18_4 j
  · intro j
    have hj : (Fin.ofNat 64 (40+j.val)).val = 40+j.val := by
      change (40+j.val) % 64 = 40+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block18_5 j
  · intro j
    have hj : (Fin.ofNat 64 (48+j.val)).val = 48+j.val := by
      change (48+j.val) % 64 = 48+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block18_6 j
  · intro j
    have hj : (Fin.ofNat 64 (56+j.val)).val = 56+j.val := by
      change (56+j.val) % 64 = 56+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block18_7 j

private theorem block19_0 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1216+j.val)) = true := by decide +kernel

private theorem block19_1 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1224+j.val)) = true := by decide +kernel

private theorem block19_2 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1232+j.val)) = true := by decide +kernel

private theorem block19_3 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1240+j.val)) = true := by decide +kernel

private theorem block19_4 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1248+j.val)) = true := by decide +kernel

private theorem block19_5 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1256+j.val)) = true := by decide +kernel

private theorem block19_6 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1264+j.val)) = true := by decide +kernel

private theorem block19_7 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1272+j.val)) = true := by decide +kernel

private theorem block19 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1216+j.val)) = true := by
  apply RankWitness.all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k
  · intro j
    have hj : (Fin.ofNat 64 (0+j.val)).val = 0+j.val := by
      change (0+j.val) % 64 = 0+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block19_0 j
  · intro j
    have hj : (Fin.ofNat 64 (8+j.val)).val = 8+j.val := by
      change (8+j.val) % 64 = 8+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block19_1 j
  · intro j
    have hj : (Fin.ofNat 64 (16+j.val)).val = 16+j.val := by
      change (16+j.val) % 64 = 16+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block19_2 j
  · intro j
    have hj : (Fin.ofNat 64 (24+j.val)).val = 24+j.val := by
      change (24+j.val) % 64 = 24+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block19_3 j
  · intro j
    have hj : (Fin.ofNat 64 (32+j.val)).val = 32+j.val := by
      change (32+j.val) % 64 = 32+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block19_4 j
  · intro j
    have hj : (Fin.ofNat 64 (40+j.val)).val = 40+j.val := by
      change (40+j.val) % 64 = 40+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block19_5 j
  · intro j
    have hj : (Fin.ofNat 64 (48+j.val)).val = 48+j.val := by
      change (48+j.val) % 64 = 48+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block19_6 j
  · intro j
    have hj : (Fin.ofNat 64 (56+j.val)).val = 56+j.val := by
      change (56+j.val) % 64 = 56+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block19_7 j

private theorem block20_0 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1280+j.val)) = true := by decide +kernel

private theorem block20_1 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1288+j.val)) = true := by decide +kernel

private theorem block20_2 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1296+j.val)) = true := by decide +kernel

private theorem block20_3 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1304+j.val)) = true := by decide +kernel

private theorem block20_4 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1312+j.val)) = true := by decide +kernel

private theorem block20_5 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1320+j.val)) = true := by decide +kernel

private theorem block20_6 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1328+j.val)) = true := by decide +kernel

private theorem block20_7 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1336+j.val)) = true := by decide +kernel

private theorem block20 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1280+j.val)) = true := by
  apply RankWitness.all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k
  · intro j
    have hj : (Fin.ofNat 64 (0+j.val)).val = 0+j.val := by
      change (0+j.val) % 64 = 0+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block20_0 j
  · intro j
    have hj : (Fin.ofNat 64 (8+j.val)).val = 8+j.val := by
      change (8+j.val) % 64 = 8+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block20_1 j
  · intro j
    have hj : (Fin.ofNat 64 (16+j.val)).val = 16+j.val := by
      change (16+j.val) % 64 = 16+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block20_2 j
  · intro j
    have hj : (Fin.ofNat 64 (24+j.val)).val = 24+j.val := by
      change (24+j.val) % 64 = 24+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block20_3 j
  · intro j
    have hj : (Fin.ofNat 64 (32+j.val)).val = 32+j.val := by
      change (32+j.val) % 64 = 32+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block20_4 j
  · intro j
    have hj : (Fin.ofNat 64 (40+j.val)).val = 40+j.val := by
      change (40+j.val) % 64 = 40+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block20_5 j
  · intro j
    have hj : (Fin.ofNat 64 (48+j.val)).val = 48+j.val := by
      change (48+j.val) % 64 = 48+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block20_6 j
  · intro j
    have hj : (Fin.ofNat 64 (56+j.val)).val = 56+j.val := by
      change (56+j.val) % 64 = 56+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block20_7 j

private theorem block21_0 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1344+j.val)) = true := by decide +kernel

private theorem block21_1 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1352+j.val)) = true := by decide +kernel

private theorem block21_2 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1360+j.val)) = true := by decide +kernel

private theorem block21_3 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1368+j.val)) = true := by decide +kernel

private theorem block21_4 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1376+j.val)) = true := by decide +kernel

private theorem block21_5 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1384+j.val)) = true := by decide +kernel

private theorem block21_6 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1392+j.val)) = true := by decide +kernel

private theorem block21_7 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1400+j.val)) = true := by decide +kernel

private theorem block21 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1344+j.val)) = true := by
  apply RankWitness.all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k
  · intro j
    have hj : (Fin.ofNat 64 (0+j.val)).val = 0+j.val := by
      change (0+j.val) % 64 = 0+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block21_0 j
  · intro j
    have hj : (Fin.ofNat 64 (8+j.val)).val = 8+j.val := by
      change (8+j.val) % 64 = 8+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block21_1 j
  · intro j
    have hj : (Fin.ofNat 64 (16+j.val)).val = 16+j.val := by
      change (16+j.val) % 64 = 16+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block21_2 j
  · intro j
    have hj : (Fin.ofNat 64 (24+j.val)).val = 24+j.val := by
      change (24+j.val) % 64 = 24+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block21_3 j
  · intro j
    have hj : (Fin.ofNat 64 (32+j.val)).val = 32+j.val := by
      change (32+j.val) % 64 = 32+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block21_4 j
  · intro j
    have hj : (Fin.ofNat 64 (40+j.val)).val = 40+j.val := by
      change (40+j.val) % 64 = 40+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block21_5 j
  · intro j
    have hj : (Fin.ofNat 64 (48+j.val)).val = 48+j.val := by
      change (48+j.val) % 64 = 48+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block21_6 j
  · intro j
    have hj : (Fin.ofNat 64 (56+j.val)).val = 56+j.val := by
      change (56+j.val) % 64 = 56+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block21_7 j

private theorem block22_0 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1408+j.val)) = true := by decide +kernel

private theorem block22_1 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1416+j.val)) = true := by decide +kernel

private theorem block22_2 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1424+j.val)) = true := by decide +kernel

private theorem block22_3 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1432+j.val)) = true := by decide +kernel

private theorem block22_4 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1440+j.val)) = true := by decide +kernel

private theorem block22_5 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1448+j.val)) = true := by decide +kernel

private theorem block22_6 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1456+j.val)) = true := by decide +kernel

private theorem block22_7 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1464+j.val)) = true := by decide +kernel

private theorem block22 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1408+j.val)) = true := by
  apply RankWitness.all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k
  · intro j
    have hj : (Fin.ofNat 64 (0+j.val)).val = 0+j.val := by
      change (0+j.val) % 64 = 0+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block22_0 j
  · intro j
    have hj : (Fin.ofNat 64 (8+j.val)).val = 8+j.val := by
      change (8+j.val) % 64 = 8+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block22_1 j
  · intro j
    have hj : (Fin.ofNat 64 (16+j.val)).val = 16+j.val := by
      change (16+j.val) % 64 = 16+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block22_2 j
  · intro j
    have hj : (Fin.ofNat 64 (24+j.val)).val = 24+j.val := by
      change (24+j.val) % 64 = 24+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block22_3 j
  · intro j
    have hj : (Fin.ofNat 64 (32+j.val)).val = 32+j.val := by
      change (32+j.val) % 64 = 32+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block22_4 j
  · intro j
    have hj : (Fin.ofNat 64 (40+j.val)).val = 40+j.val := by
      change (40+j.val) % 64 = 40+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block22_5 j
  · intro j
    have hj : (Fin.ofNat 64 (48+j.val)).val = 48+j.val := by
      change (48+j.val) % 64 = 48+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block22_6 j
  · intro j
    have hj : (Fin.ofNat 64 (56+j.val)).val = 56+j.val := by
      change (56+j.val) % 64 = 56+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block22_7 j

private theorem block23_0 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1472+j.val)) = true := by decide +kernel

private theorem block23_1 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1480+j.val)) = true := by decide +kernel

private theorem block23_2 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1488+j.val)) = true := by decide +kernel

private theorem block23_3 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1496+j.val)) = true := by decide +kernel

private theorem block23_4 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1504+j.val)) = true := by decide +kernel

private theorem block23_5 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1512+j.val)) = true := by decide +kernel

private theorem block23_6 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1520+j.val)) = true := by decide +kernel

private theorem block23_7 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1528+j.val)) = true := by decide +kernel

private theorem block23 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1472+j.val)) = true := by
  apply RankWitness.all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k
  · intro j
    have hj : (Fin.ofNat 64 (0+j.val)).val = 0+j.val := by
      change (0+j.val) % 64 = 0+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block23_0 j
  · intro j
    have hj : (Fin.ofNat 64 (8+j.val)).val = 8+j.val := by
      change (8+j.val) % 64 = 8+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block23_1 j
  · intro j
    have hj : (Fin.ofNat 64 (16+j.val)).val = 16+j.val := by
      change (16+j.val) % 64 = 16+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block23_2 j
  · intro j
    have hj : (Fin.ofNat 64 (24+j.val)).val = 24+j.val := by
      change (24+j.val) % 64 = 24+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block23_3 j
  · intro j
    have hj : (Fin.ofNat 64 (32+j.val)).val = 32+j.val := by
      change (32+j.val) % 64 = 32+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block23_4 j
  · intro j
    have hj : (Fin.ofNat 64 (40+j.val)).val = 40+j.val := by
      change (40+j.val) % 64 = 40+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block23_5 j
  · intro j
    have hj : (Fin.ofNat 64 (48+j.val)).val = 48+j.val := by
      change (48+j.val) % 64 = 48+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block23_6 j
  · intro j
    have hj : (Fin.ofNat 64 (56+j.val)).val = 56+j.val := by
      change (56+j.val) % 64 = 56+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block23_7 j

private theorem block24_0 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1536+j.val)) = true := by decide +kernel

private theorem block24_1 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1544+j.val)) = true := by decide +kernel

private theorem block24_2 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1552+j.val)) = true := by decide +kernel

private theorem block24_3 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1560+j.val)) = true := by decide +kernel

private theorem block24_4 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1568+j.val)) = true := by decide +kernel

private theorem block24_5 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1576+j.val)) = true := by decide +kernel

private theorem block24_6 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1584+j.val)) = true := by decide +kernel

private theorem block24_7 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1592+j.val)) = true := by decide +kernel

private theorem block24 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1536+j.val)) = true := by
  apply RankWitness.all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k
  · intro j
    have hj : (Fin.ofNat 64 (0+j.val)).val = 0+j.val := by
      change (0+j.val) % 64 = 0+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block24_0 j
  · intro j
    have hj : (Fin.ofNat 64 (8+j.val)).val = 8+j.val := by
      change (8+j.val) % 64 = 8+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block24_1 j
  · intro j
    have hj : (Fin.ofNat 64 (16+j.val)).val = 16+j.val := by
      change (16+j.val) % 64 = 16+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block24_2 j
  · intro j
    have hj : (Fin.ofNat 64 (24+j.val)).val = 24+j.val := by
      change (24+j.val) % 64 = 24+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block24_3 j
  · intro j
    have hj : (Fin.ofNat 64 (32+j.val)).val = 32+j.val := by
      change (32+j.val) % 64 = 32+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block24_4 j
  · intro j
    have hj : (Fin.ofNat 64 (40+j.val)).val = 40+j.val := by
      change (40+j.val) % 64 = 40+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block24_5 j
  · intro j
    have hj : (Fin.ofNat 64 (48+j.val)).val = 48+j.val := by
      change (48+j.val) % 64 = 48+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block24_6 j
  · intro j
    have hj : (Fin.ofNat 64 (56+j.val)).val = 56+j.val := by
      change (56+j.val) % 64 = 56+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block24_7 j

private theorem block25_0 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1600+j.val)) = true := by decide +kernel

private theorem block25_1 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1608+j.val)) = true := by decide +kernel

private theorem block25_2 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1616+j.val)) = true := by decide +kernel

private theorem block25_3 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1624+j.val)) = true := by decide +kernel

private theorem block25_4 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1632+j.val)) = true := by decide +kernel

private theorem block25_5 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1640+j.val)) = true := by decide +kernel

private theorem block25_6 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1648+j.val)) = true := by decide +kernel

private theorem block25_7 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1656+j.val)) = true := by decide +kernel

private theorem block25 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1600+j.val)) = true := by
  apply RankWitness.all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k
  · intro j
    have hj : (Fin.ofNat 64 (0+j.val)).val = 0+j.val := by
      change (0+j.val) % 64 = 0+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block25_0 j
  · intro j
    have hj : (Fin.ofNat 64 (8+j.val)).val = 8+j.val := by
      change (8+j.val) % 64 = 8+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block25_1 j
  · intro j
    have hj : (Fin.ofNat 64 (16+j.val)).val = 16+j.val := by
      change (16+j.val) % 64 = 16+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block25_2 j
  · intro j
    have hj : (Fin.ofNat 64 (24+j.val)).val = 24+j.val := by
      change (24+j.val) % 64 = 24+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block25_3 j
  · intro j
    have hj : (Fin.ofNat 64 (32+j.val)).val = 32+j.val := by
      change (32+j.val) % 64 = 32+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block25_4 j
  · intro j
    have hj : (Fin.ofNat 64 (40+j.val)).val = 40+j.val := by
      change (40+j.val) % 64 = 40+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block25_5 j
  · intro j
    have hj : (Fin.ofNat 64 (48+j.val)).val = 48+j.val := by
      change (48+j.val) % 64 = 48+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block25_6 j
  · intro j
    have hj : (Fin.ofNat 64 (56+j.val)).val = 56+j.val := by
      change (56+j.val) % 64 = 56+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block25_7 j

private theorem block26_0 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1664+j.val)) = true := by decide +kernel

private theorem block26_1 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1672+j.val)) = true := by decide +kernel

private theorem block26_2 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1680+j.val)) = true := by decide +kernel

private theorem block26_3 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1688+j.val)) = true := by decide +kernel

private theorem block26_4 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1696+j.val)) = true := by decide +kernel

private theorem block26_5 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1704+j.val)) = true := by decide +kernel

private theorem block26_6 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1712+j.val)) = true := by decide +kernel

private theorem block26_7 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1720+j.val)) = true := by decide +kernel

private theorem block26 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1664+j.val)) = true := by
  apply RankWitness.all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k
  · intro j
    have hj : (Fin.ofNat 64 (0+j.val)).val = 0+j.val := by
      change (0+j.val) % 64 = 0+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block26_0 j
  · intro j
    have hj : (Fin.ofNat 64 (8+j.val)).val = 8+j.val := by
      change (8+j.val) % 64 = 8+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block26_1 j
  · intro j
    have hj : (Fin.ofNat 64 (16+j.val)).val = 16+j.val := by
      change (16+j.val) % 64 = 16+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block26_2 j
  · intro j
    have hj : (Fin.ofNat 64 (24+j.val)).val = 24+j.val := by
      change (24+j.val) % 64 = 24+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block26_3 j
  · intro j
    have hj : (Fin.ofNat 64 (32+j.val)).val = 32+j.val := by
      change (32+j.val) % 64 = 32+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block26_4 j
  · intro j
    have hj : (Fin.ofNat 64 (40+j.val)).val = 40+j.val := by
      change (40+j.val) % 64 = 40+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block26_5 j
  · intro j
    have hj : (Fin.ofNat 64 (48+j.val)).val = 48+j.val := by
      change (48+j.val) % 64 = 48+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block26_6 j
  · intro j
    have hj : (Fin.ofNat 64 (56+j.val)).val = 56+j.val := by
      change (56+j.val) % 64 = 56+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block26_7 j

private theorem block27_0 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1728+j.val)) = true := by decide +kernel

private theorem block27_1 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1736+j.val)) = true := by decide +kernel

private theorem block27_2 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1744+j.val)) = true := by decide +kernel

private theorem block27_3 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1752+j.val)) = true := by decide +kernel

private theorem block27_4 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1760+j.val)) = true := by decide +kernel

private theorem block27_5 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1768+j.val)) = true := by decide +kernel

private theorem block27_6 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1776+j.val)) = true := by decide +kernel

private theorem block27_7 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1784+j.val)) = true := by decide +kernel

private theorem block27 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1728+j.val)) = true := by
  apply RankWitness.all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k
  · intro j
    have hj : (Fin.ofNat 64 (0+j.val)).val = 0+j.val := by
      change (0+j.val) % 64 = 0+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block27_0 j
  · intro j
    have hj : (Fin.ofNat 64 (8+j.val)).val = 8+j.val := by
      change (8+j.val) % 64 = 8+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block27_1 j
  · intro j
    have hj : (Fin.ofNat 64 (16+j.val)).val = 16+j.val := by
      change (16+j.val) % 64 = 16+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block27_2 j
  · intro j
    have hj : (Fin.ofNat 64 (24+j.val)).val = 24+j.val := by
      change (24+j.val) % 64 = 24+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block27_3 j
  · intro j
    have hj : (Fin.ofNat 64 (32+j.val)).val = 32+j.val := by
      change (32+j.val) % 64 = 32+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block27_4 j
  · intro j
    have hj : (Fin.ofNat 64 (40+j.val)).val = 40+j.val := by
      change (40+j.val) % 64 = 40+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block27_5 j
  · intro j
    have hj : (Fin.ofNat 64 (48+j.val)).val = 48+j.val := by
      change (48+j.val) % 64 = 48+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block27_6 j
  · intro j
    have hj : (Fin.ofNat 64 (56+j.val)).val = 56+j.val := by
      change (56+j.val) % 64 = 56+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block27_7 j

private theorem block28_0 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1792+j.val)) = true := by decide +kernel

private theorem block28_1 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1800+j.val)) = true := by decide +kernel

private theorem block28_2 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1808+j.val)) = true := by decide +kernel

private theorem block28_3 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1816+j.val)) = true := by decide +kernel

private theorem block28_4 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1824+j.val)) = true := by decide +kernel

private theorem block28_5 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1832+j.val)) = true := by decide +kernel

private theorem block28_6 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1840+j.val)) = true := by decide +kernel

private theorem block28_7 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1848+j.val)) = true := by decide +kernel

private theorem block28 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1792+j.val)) = true := by
  apply RankWitness.all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k
  · intro j
    have hj : (Fin.ofNat 64 (0+j.val)).val = 0+j.val := by
      change (0+j.val) % 64 = 0+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block28_0 j
  · intro j
    have hj : (Fin.ofNat 64 (8+j.val)).val = 8+j.val := by
      change (8+j.val) % 64 = 8+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block28_1 j
  · intro j
    have hj : (Fin.ofNat 64 (16+j.val)).val = 16+j.val := by
      change (16+j.val) % 64 = 16+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block28_2 j
  · intro j
    have hj : (Fin.ofNat 64 (24+j.val)).val = 24+j.val := by
      change (24+j.val) % 64 = 24+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block28_3 j
  · intro j
    have hj : (Fin.ofNat 64 (32+j.val)).val = 32+j.val := by
      change (32+j.val) % 64 = 32+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block28_4 j
  · intro j
    have hj : (Fin.ofNat 64 (40+j.val)).val = 40+j.val := by
      change (40+j.val) % 64 = 40+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block28_5 j
  · intro j
    have hj : (Fin.ofNat 64 (48+j.val)).val = 48+j.val := by
      change (48+j.val) % 64 = 48+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block28_6 j
  · intro j
    have hj : (Fin.ofNat 64 (56+j.val)).val = 56+j.val := by
      change (56+j.val) % 64 = 56+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block28_7 j

private theorem block29_0 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1856+j.val)) = true := by decide +kernel

private theorem block29_1 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1864+j.val)) = true := by decide +kernel

private theorem block29_2 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1872+j.val)) = true := by decide +kernel

private theorem block29_3 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1880+j.val)) = true := by decide +kernel

private theorem block29_4 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1888+j.val)) = true := by decide +kernel

private theorem block29_5 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1896+j.val)) = true := by decide +kernel

private theorem block29_6 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1904+j.val)) = true := by decide +kernel

private theorem block29_7 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1912+j.val)) = true := by decide +kernel

private theorem block29 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1856+j.val)) = true := by
  apply RankWitness.all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k
  · intro j
    have hj : (Fin.ofNat 64 (0+j.val)).val = 0+j.val := by
      change (0+j.val) % 64 = 0+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block29_0 j
  · intro j
    have hj : (Fin.ofNat 64 (8+j.val)).val = 8+j.val := by
      change (8+j.val) % 64 = 8+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block29_1 j
  · intro j
    have hj : (Fin.ofNat 64 (16+j.val)).val = 16+j.val := by
      change (16+j.val) % 64 = 16+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block29_2 j
  · intro j
    have hj : (Fin.ofNat 64 (24+j.val)).val = 24+j.val := by
      change (24+j.val) % 64 = 24+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block29_3 j
  · intro j
    have hj : (Fin.ofNat 64 (32+j.val)).val = 32+j.val := by
      change (32+j.val) % 64 = 32+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block29_4 j
  · intro j
    have hj : (Fin.ofNat 64 (40+j.val)).val = 40+j.val := by
      change (40+j.val) % 64 = 40+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block29_5 j
  · intro j
    have hj : (Fin.ofNat 64 (48+j.val)).val = 48+j.val := by
      change (48+j.val) % 64 = 48+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block29_6 j
  · intro j
    have hj : (Fin.ofNat 64 (56+j.val)).val = 56+j.val := by
      change (56+j.val) % 64 = 56+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block29_7 j

private theorem block30_0 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1920+j.val)) = true := by decide +kernel

private theorem block30_1 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1928+j.val)) = true := by decide +kernel

private theorem block30_2 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1936+j.val)) = true := by decide +kernel

private theorem block30_3 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1944+j.val)) = true := by decide +kernel

private theorem block30_4 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1952+j.val)) = true := by decide +kernel

private theorem block30_5 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1960+j.val)) = true := by decide +kernel

private theorem block30_6 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1968+j.val)) = true := by decide +kernel

private theorem block30_7 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1976+j.val)) = true := by decide +kernel

private theorem block30 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1920+j.val)) = true := by
  apply RankWitness.all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k
  · intro j
    have hj : (Fin.ofNat 64 (0+j.val)).val = 0+j.val := by
      change (0+j.val) % 64 = 0+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block30_0 j
  · intro j
    have hj : (Fin.ofNat 64 (8+j.val)).val = 8+j.val := by
      change (8+j.val) % 64 = 8+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block30_1 j
  · intro j
    have hj : (Fin.ofNat 64 (16+j.val)).val = 16+j.val := by
      change (16+j.val) % 64 = 16+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block30_2 j
  · intro j
    have hj : (Fin.ofNat 64 (24+j.val)).val = 24+j.val := by
      change (24+j.val) % 64 = 24+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block30_3 j
  · intro j
    have hj : (Fin.ofNat 64 (32+j.val)).val = 32+j.val := by
      change (32+j.val) % 64 = 32+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block30_4 j
  · intro j
    have hj : (Fin.ofNat 64 (40+j.val)).val = 40+j.val := by
      change (40+j.val) % 64 = 40+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block30_5 j
  · intro j
    have hj : (Fin.ofNat 64 (48+j.val)).val = 48+j.val := by
      change (48+j.val) % 64 = 48+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block30_6 j
  · intro j
    have hj : (Fin.ofNat 64 (56+j.val)).val = 56+j.val := by
      change (56+j.val) % 64 = 56+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block30_7 j

private theorem block31_0 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1984+j.val)) = true := by decide +kernel

private theorem block31_1 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1992+j.val)) = true := by decide +kernel

private theorem block31_2 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (2000+j.val)) = true := by decide +kernel

private theorem block31_3 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (2008+j.val)) = true := by decide +kernel

private theorem block31_4 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (2016+j.val)) = true := by decide +kernel

private theorem block31_5 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (2024+j.val)) = true := by decide +kernel

private theorem block31_6 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (2032+j.val)) = true := by decide +kernel

private theorem block31_7 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (2040+j.val)) = true := by decide +kernel

private theorem block31 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1984+j.val)) = true := by
  apply RankWitness.all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k
  · intro j
    have hj : (Fin.ofNat 64 (0+j.val)).val = 0+j.val := by
      change (0+j.val) % 64 = 0+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block31_0 j
  · intro j
    have hj : (Fin.ofNat 64 (8+j.val)).val = 8+j.val := by
      change (8+j.val) % 64 = 8+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block31_1 j
  · intro j
    have hj : (Fin.ofNat 64 (16+j.val)).val = 16+j.val := by
      change (16+j.val) % 64 = 16+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block31_2 j
  · intro j
    have hj : (Fin.ofNat 64 (24+j.val)).val = 24+j.val := by
      change (24+j.val) % 64 = 24+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block31_3 j
  · intro j
    have hj : (Fin.ofNat 64 (32+j.val)).val = 32+j.val := by
      change (32+j.val) % 64 = 32+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block31_4 j
  · intro j
    have hj : (Fin.ofNat 64 (40+j.val)).val = 40+j.val := by
      change (40+j.val) % 64 = 40+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block31_5 j
  · intro j
    have hj : (Fin.ofNat 64 (48+j.val)).val = 48+j.val := by
      change (48+j.val) % 64 = 48+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block31_6 j
  · intro j
    have hj : (Fin.ofNat 64 (56+j.val)).val = 56+j.val := by
      change (56+j.val) % 64 = 56+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block31_7 j

private theorem block32_0 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (2048+j.val)) = true := by decide +kernel

private theorem block32_1 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (2056+j.val)) = true := by decide +kernel

private theorem block32_2 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (2064+j.val)) = true := by decide +kernel

private theorem block32_3 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (2072+j.val)) = true := by decide +kernel

private theorem block32_4 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (2080+j.val)) = true := by decide +kernel

private theorem block32_5 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (2088+j.val)) = true := by decide +kernel

private theorem block32_6 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (2096+j.val)) = true := by decide +kernel

private theorem block32_7 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (2104+j.val)) = true := by decide +kernel

private theorem block32 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (2048+j.val)) = true := by
  apply RankWitness.all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k
  · intro j
    have hj : (Fin.ofNat 64 (0+j.val)).val = 0+j.val := by
      change (0+j.val) % 64 = 0+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block32_0 j
  · intro j
    have hj : (Fin.ofNat 64 (8+j.val)).val = 8+j.val := by
      change (8+j.val) % 64 = 8+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block32_1 j
  · intro j
    have hj : (Fin.ofNat 64 (16+j.val)).val = 16+j.val := by
      change (16+j.val) % 64 = 16+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block32_2 j
  · intro j
    have hj : (Fin.ofNat 64 (24+j.val)).val = 24+j.val := by
      change (24+j.val) % 64 = 24+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block32_3 j
  · intro j
    have hj : (Fin.ofNat 64 (32+j.val)).val = 32+j.val := by
      change (32+j.val) % 64 = 32+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block32_4 j
  · intro j
    have hj : (Fin.ofNat 64 (40+j.val)).val = 40+j.val := by
      change (40+j.val) % 64 = 40+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block32_5 j
  · intro j
    have hj : (Fin.ofNat 64 (48+j.val)).val = 48+j.val := by
      change (48+j.val) % 64 = 48+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block32_6 j
  · intro j
    have hj : (Fin.ofNat 64 (56+j.val)).val = 56+j.val := by
      change (56+j.val) % 64 = 56+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block32_7 j

private theorem block33_0 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (2112+j.val)) = true := by decide +kernel

private theorem block33_1 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (2120+j.val)) = true := by decide +kernel

private theorem block33_2 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (2128+j.val)) = true := by decide +kernel

private theorem block33_3 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (2136+j.val)) = true := by decide +kernel

private theorem block33_4 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (2144+j.val)) = true := by decide +kernel

private theorem block33_5 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (2152+j.val)) = true := by decide +kernel

private theorem block33_6 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (2160+j.val)) = true := by decide +kernel

private theorem block33_7 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (2168+j.val)) = true := by decide +kernel

private theorem block33 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (2112+j.val)) = true := by
  apply RankWitness.all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k
  · intro j
    have hj : (Fin.ofNat 64 (0+j.val)).val = 0+j.val := by
      change (0+j.val) % 64 = 0+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block33_0 j
  · intro j
    have hj : (Fin.ofNat 64 (8+j.val)).val = 8+j.val := by
      change (8+j.val) % 64 = 8+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block33_1 j
  · intro j
    have hj : (Fin.ofNat 64 (16+j.val)).val = 16+j.val := by
      change (16+j.val) % 64 = 16+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block33_2 j
  · intro j
    have hj : (Fin.ofNat 64 (24+j.val)).val = 24+j.val := by
      change (24+j.val) % 64 = 24+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block33_3 j
  · intro j
    have hj : (Fin.ofNat 64 (32+j.val)).val = 32+j.val := by
      change (32+j.val) % 64 = 32+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block33_4 j
  · intro j
    have hj : (Fin.ofNat 64 (40+j.val)).val = 40+j.val := by
      change (40+j.val) % 64 = 40+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block33_5 j
  · intro j
    have hj : (Fin.ofNat 64 (48+j.val)).val = 48+j.val := by
      change (48+j.val) % 64 = 48+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block33_6 j
  · intro j
    have hj : (Fin.ofNat 64 (56+j.val)).val = 56+j.val := by
      change (56+j.val) % 64 = 56+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block33_7 j

private theorem block34_0 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (2176+j.val)) = true := by decide +kernel

private theorem block34_1 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (2184+j.val)) = true := by decide +kernel

private theorem block34_2 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (2192+j.val)) = true := by decide +kernel

private theorem block34_3 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (2200+j.val)) = true := by decide +kernel

private theorem block34_4 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (2208+j.val)) = true := by decide +kernel

private theorem block34_5 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (2216+j.val)) = true := by decide +kernel

private theorem block34_6 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (2224+j.val)) = true := by decide +kernel

private theorem block34_7 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (2232+j.val)) = true := by decide +kernel

private theorem block34 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (2176+j.val)) = true := by
  apply RankWitness.all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k
  · intro j
    have hj : (Fin.ofNat 64 (0+j.val)).val = 0+j.val := by
      change (0+j.val) % 64 = 0+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block34_0 j
  · intro j
    have hj : (Fin.ofNat 64 (8+j.val)).val = 8+j.val := by
      change (8+j.val) % 64 = 8+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block34_1 j
  · intro j
    have hj : (Fin.ofNat 64 (16+j.val)).val = 16+j.val := by
      change (16+j.val) % 64 = 16+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block34_2 j
  · intro j
    have hj : (Fin.ofNat 64 (24+j.val)).val = 24+j.val := by
      change (24+j.val) % 64 = 24+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block34_3 j
  · intro j
    have hj : (Fin.ofNat 64 (32+j.val)).val = 32+j.val := by
      change (32+j.val) % 64 = 32+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block34_4 j
  · intro j
    have hj : (Fin.ofNat 64 (40+j.val)).val = 40+j.val := by
      change (40+j.val) % 64 = 40+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block34_5 j
  · intro j
    have hj : (Fin.ofNat 64 (48+j.val)).val = 48+j.val := by
      change (48+j.val) % 64 = 48+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block34_6 j
  · intro j
    have hj : (Fin.ofNat 64 (56+j.val)).val = 56+j.val := by
      change (56+j.val) % 64 = 56+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block34_7 j

private theorem block35_0 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (2240+j.val)) = true := by decide +kernel

private theorem block35_1 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (2248+j.val)) = true := by decide +kernel

private theorem block35_2 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (2256+j.val)) = true := by decide +kernel

private theorem block35_3 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (2264+j.val)) = true := by decide +kernel

private theorem block35_4 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (2272+j.val)) = true := by decide +kernel

private theorem block35_5 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (2280+j.val)) = true := by decide +kernel

private theorem block35_6 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (2288+j.val)) = true := by decide +kernel

private theorem block35_7 : ∀ j : Fin 8,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (2296+j.val)) = true := by decide +kernel

private theorem block35 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (2240+j.val)) = true := by
  apply RankWitness.all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k
  · intro j
    have hj : (Fin.ofNat 64 (0+j.val)).val = 0+j.val := by
      change (0+j.val) % 64 = 0+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block35_0 j
  · intro j
    have hj : (Fin.ofNat 64 (8+j.val)).val = 8+j.val := by
      change (8+j.val) % 64 = 8+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block35_1 j
  · intro j
    have hj : (Fin.ofNat 64 (16+j.val)).val = 16+j.val := by
      change (16+j.val) % 64 = 16+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block35_2 j
  · intro j
    have hj : (Fin.ofNat 64 (24+j.val)).val = 24+j.val := by
      change (24+j.val) % 64 = 24+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block35_3 j
  · intro j
    have hj : (Fin.ofNat 64 (32+j.val)).val = 32+j.val := by
      change (32+j.val) % 64 = 32+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block35_4 j
  · intro j
    have hj : (Fin.ofNat 64 (40+j.val)).val = 40+j.val := by
      change (40+j.val) % 64 = 40+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block35_5 j
  · intro j
    have hj : (Fin.ofNat 64 (48+j.val)).val = 48+j.val := by
      change (48+j.val) % 64 = 48+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block35_6 j
  · intro j
    have hj : (Fin.ofNat 64 (56+j.val)).val = 56+j.val := by
      change (56+j.val) % 64 = 56+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using block35_7 j

theorem dps48_step_checked : ∀ i : Fin 2304, checkStep 3 dpsOriginal dpsTrace i = true := by
  apply RankWitness.all_of_blocks _ 36 (by decide)
  intro b
  fin_cases b
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15
  · exact block16
  · exact block17
  · exact block18
  · exact block19
  · exact block20
  · exact block21
  · exact block22
  · exact block23
  · exact block24
  · exact block25
  · exact block26
  · exact block27
  · exact block28
  · exact block29
  · exact block30
  · exact block31
  · exact block32
  · exact block33
  · exact block34
  · exact block35

end Brent.Paper2
