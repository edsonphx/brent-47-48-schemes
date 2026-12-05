import Brent.Paper2.Rank.Base
import Brent.Paper2.Rank.CheckBlocks

namespace Brent.Paper2
open Brent.PackedRank
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem block0_0 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (0+j.val)) = true := by decide +kernel

private theorem block0_1 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (8+j.val)) = true := by decide +kernel

private theorem block0_2 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (16+j.val)) = true := by decide +kernel

private theorem block0_3 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (24+j.val)) = true := by decide +kernel

private theorem block0_4 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (32+j.val)) = true := by decide +kernel

private theorem block0_5 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (40+j.val)) = true := by decide +kernel

private theorem block0_6 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (48+j.val)) = true := by decide +kernel

private theorem block0_7 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (56+j.val)) = true := by decide +kernel

private theorem block0 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (0+j.val)) = true := by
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
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (64+j.val)) = true := by decide +kernel

private theorem block1_1 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (72+j.val)) = true := by decide +kernel

private theorem block1_2 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (80+j.val)) = true := by decide +kernel

private theorem block1_3 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (88+j.val)) = true := by decide +kernel

private theorem block1_4 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (96+j.val)) = true := by decide +kernel

private theorem block1_5 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (104+j.val)) = true := by decide +kernel

private theorem block1_6 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (112+j.val)) = true := by decide +kernel

private theorem block1_7 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (120+j.val)) = true := by decide +kernel

private theorem block1 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (64+j.val)) = true := by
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
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (128+j.val)) = true := by decide +kernel

private theorem block2_1 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (136+j.val)) = true := by decide +kernel

private theorem block2_2 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (144+j.val)) = true := by decide +kernel

private theorem block2_3 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (152+j.val)) = true := by decide +kernel

private theorem block2_4 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (160+j.val)) = true := by decide +kernel

private theorem block2_5 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (168+j.val)) = true := by decide +kernel

private theorem block2_6 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (176+j.val)) = true := by decide +kernel

private theorem block2_7 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (184+j.val)) = true := by decide +kernel

private theorem block2 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (128+j.val)) = true := by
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
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (192+j.val)) = true := by decide +kernel

private theorem block3_1 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (200+j.val)) = true := by decide +kernel

private theorem block3_2 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (208+j.val)) = true := by decide +kernel

private theorem block3_3 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (216+j.val)) = true := by decide +kernel

private theorem block3_4 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (224+j.val)) = true := by decide +kernel

private theorem block3_5 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (232+j.val)) = true := by decide +kernel

private theorem block3_6 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (240+j.val)) = true := by decide +kernel

private theorem block3_7 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (248+j.val)) = true := by decide +kernel

private theorem block3 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (192+j.val)) = true := by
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
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (256+j.val)) = true := by decide +kernel

private theorem block4_1 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (264+j.val)) = true := by decide +kernel

private theorem block4_2 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (272+j.val)) = true := by decide +kernel

private theorem block4_3 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (280+j.val)) = true := by decide +kernel

private theorem block4_4 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (288+j.val)) = true := by decide +kernel

private theorem block4_5 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (296+j.val)) = true := by decide +kernel

private theorem block4_6 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (304+j.val)) = true := by decide +kernel

private theorem block4_7 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (312+j.val)) = true := by decide +kernel

private theorem block4 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (256+j.val)) = true := by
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
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (320+j.val)) = true := by decide +kernel

private theorem block5_1 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (328+j.val)) = true := by decide +kernel

private theorem block5_2 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (336+j.val)) = true := by decide +kernel

private theorem block5_3 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (344+j.val)) = true := by decide +kernel

private theorem block5_4 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (352+j.val)) = true := by decide +kernel

private theorem block5_5 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (360+j.val)) = true := by decide +kernel

private theorem block5_6 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (368+j.val)) = true := by decide +kernel

private theorem block5_7 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (376+j.val)) = true := by decide +kernel

private theorem block5 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (320+j.val)) = true := by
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
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (384+j.val)) = true := by decide +kernel

private theorem block6_1 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (392+j.val)) = true := by decide +kernel

private theorem block6_2 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (400+j.val)) = true := by decide +kernel

private theorem block6_3 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (408+j.val)) = true := by decide +kernel

private theorem block6_4 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (416+j.val)) = true := by decide +kernel

private theorem block6_5 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (424+j.val)) = true := by decide +kernel

private theorem block6_6 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (432+j.val)) = true := by decide +kernel

private theorem block6_7 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (440+j.val)) = true := by decide +kernel

private theorem block6 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (384+j.val)) = true := by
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
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (448+j.val)) = true := by decide +kernel

private theorem block7_1 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (456+j.val)) = true := by decide +kernel

private theorem block7_2 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (464+j.val)) = true := by decide +kernel

private theorem block7_3 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (472+j.val)) = true := by decide +kernel

private theorem block7_4 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (480+j.val)) = true := by decide +kernel

private theorem block7_5 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (488+j.val)) = true := by decide +kernel

private theorem block7_6 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (496+j.val)) = true := by decide +kernel

private theorem block7_7 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (504+j.val)) = true := by decide +kernel

private theorem block7 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (448+j.val)) = true := by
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
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (512+j.val)) = true := by decide +kernel

private theorem block8_1 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (520+j.val)) = true := by decide +kernel

private theorem block8_2 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (528+j.val)) = true := by decide +kernel

private theorem block8_3 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (536+j.val)) = true := by decide +kernel

private theorem block8_4 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (544+j.val)) = true := by decide +kernel

private theorem block8_5 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (552+j.val)) = true := by decide +kernel

private theorem block8_6 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (560+j.val)) = true := by decide +kernel

private theorem block8_7 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (568+j.val)) = true := by decide +kernel

private theorem block8 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (512+j.val)) = true := by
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
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (576+j.val)) = true := by decide +kernel

private theorem block9_1 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (584+j.val)) = true := by decide +kernel

private theorem block9_2 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (592+j.val)) = true := by decide +kernel

private theorem block9_3 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (600+j.val)) = true := by decide +kernel

private theorem block9_4 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (608+j.val)) = true := by decide +kernel

private theorem block9_5 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (616+j.val)) = true := by decide +kernel

private theorem block9_6 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (624+j.val)) = true := by decide +kernel

private theorem block9_7 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (632+j.val)) = true := by decide +kernel

private theorem block9 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (576+j.val)) = true := by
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
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (640+j.val)) = true := by decide +kernel

private theorem block10_1 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (648+j.val)) = true := by decide +kernel

private theorem block10_2 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (656+j.val)) = true := by decide +kernel

private theorem block10_3 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (664+j.val)) = true := by decide +kernel

private theorem block10_4 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (672+j.val)) = true := by decide +kernel

private theorem block10_5 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (680+j.val)) = true := by decide +kernel

private theorem block10_6 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (688+j.val)) = true := by decide +kernel

private theorem block10_7 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (696+j.val)) = true := by decide +kernel

private theorem block10 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (640+j.val)) = true := by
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
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (704+j.val)) = true := by decide +kernel

private theorem block11_1 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (712+j.val)) = true := by decide +kernel

private theorem block11_2 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (720+j.val)) = true := by decide +kernel

private theorem block11_3 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (728+j.val)) = true := by decide +kernel

private theorem block11_4 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (736+j.val)) = true := by decide +kernel

private theorem block11_5 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (744+j.val)) = true := by decide +kernel

private theorem block11_6 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (752+j.val)) = true := by decide +kernel

private theorem block11_7 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (760+j.val)) = true := by decide +kernel

private theorem block11 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (704+j.val)) = true := by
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
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (768+j.val)) = true := by decide +kernel

private theorem block12_1 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (776+j.val)) = true := by decide +kernel

private theorem block12_2 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (784+j.val)) = true := by decide +kernel

private theorem block12_3 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (792+j.val)) = true := by decide +kernel

private theorem block12_4 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (800+j.val)) = true := by decide +kernel

private theorem block12_5 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (808+j.val)) = true := by decide +kernel

private theorem block12_6 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (816+j.val)) = true := by decide +kernel

private theorem block12_7 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (824+j.val)) = true := by decide +kernel

private theorem block12 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (768+j.val)) = true := by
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
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (832+j.val)) = true := by decide +kernel

private theorem block13_1 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (840+j.val)) = true := by decide +kernel

private theorem block13_2 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (848+j.val)) = true := by decide +kernel

private theorem block13_3 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (856+j.val)) = true := by decide +kernel

private theorem block13_4 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (864+j.val)) = true := by decide +kernel

private theorem block13_5 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (872+j.val)) = true := by decide +kernel

private theorem block13_6 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (880+j.val)) = true := by decide +kernel

private theorem block13_7 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (888+j.val)) = true := by decide +kernel

private theorem block13 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (832+j.val)) = true := by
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
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (896+j.val)) = true := by decide +kernel

private theorem block14_1 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (904+j.val)) = true := by decide +kernel

private theorem block14_2 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (912+j.val)) = true := by decide +kernel

private theorem block14_3 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (920+j.val)) = true := by decide +kernel

private theorem block14_4 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (928+j.val)) = true := by decide +kernel

private theorem block14_5 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (936+j.val)) = true := by decide +kernel

private theorem block14_6 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (944+j.val)) = true := by decide +kernel

private theorem block14_7 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (952+j.val)) = true := by decide +kernel

private theorem block14 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (896+j.val)) = true := by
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
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (960+j.val)) = true := by decide +kernel

private theorem block15_1 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (968+j.val)) = true := by decide +kernel

private theorem block15_2 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (976+j.val)) = true := by decide +kernel

private theorem block15_3 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (984+j.val)) = true := by decide +kernel

private theorem block15_4 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (992+j.val)) = true := by decide +kernel

private theorem block15_5 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1000+j.val)) = true := by decide +kernel

private theorem block15_6 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1008+j.val)) = true := by decide +kernel

private theorem block15_7 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1016+j.val)) = true := by decide +kernel

private theorem block15 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (960+j.val)) = true := by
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
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1024+j.val)) = true := by decide +kernel

private theorem block16_1 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1032+j.val)) = true := by decide +kernel

private theorem block16_2 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1040+j.val)) = true := by decide +kernel

private theorem block16_3 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1048+j.val)) = true := by decide +kernel

private theorem block16_4 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1056+j.val)) = true := by decide +kernel

private theorem block16_5 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1064+j.val)) = true := by decide +kernel

private theorem block16_6 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1072+j.val)) = true := by decide +kernel

private theorem block16_7 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1080+j.val)) = true := by decide +kernel

private theorem block16 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1024+j.val)) = true := by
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
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1088+j.val)) = true := by decide +kernel

private theorem block17_1 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1096+j.val)) = true := by decide +kernel

private theorem block17_2 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1104+j.val)) = true := by decide +kernel

private theorem block17_3 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1112+j.val)) = true := by decide +kernel

private theorem block17_4 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1120+j.val)) = true := by decide +kernel

private theorem block17_5 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1128+j.val)) = true := by decide +kernel

private theorem block17_6 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1136+j.val)) = true := by decide +kernel

private theorem block17_7 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1144+j.val)) = true := by decide +kernel

private theorem block17 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1088+j.val)) = true := by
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
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1152+j.val)) = true := by decide +kernel

private theorem block18_1 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1160+j.val)) = true := by decide +kernel

private theorem block18_2 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1168+j.val)) = true := by decide +kernel

private theorem block18_3 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1176+j.val)) = true := by decide +kernel

private theorem block18_4 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1184+j.val)) = true := by decide +kernel

private theorem block18_5 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1192+j.val)) = true := by decide +kernel

private theorem block18_6 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1200+j.val)) = true := by decide +kernel

private theorem block18_7 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1208+j.val)) = true := by decide +kernel

private theorem block18 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1152+j.val)) = true := by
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
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1216+j.val)) = true := by decide +kernel

private theorem block19_1 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1224+j.val)) = true := by decide +kernel

private theorem block19_2 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1232+j.val)) = true := by decide +kernel

private theorem block19_3 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1240+j.val)) = true := by decide +kernel

private theorem block19_4 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1248+j.val)) = true := by decide +kernel

private theorem block19_5 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1256+j.val)) = true := by decide +kernel

private theorem block19_6 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1264+j.val)) = true := by decide +kernel

private theorem block19_7 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1272+j.val)) = true := by decide +kernel

private theorem block19 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1216+j.val)) = true := by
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
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1280+j.val)) = true := by decide +kernel

private theorem block20_1 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1288+j.val)) = true := by decide +kernel

private theorem block20_2 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1296+j.val)) = true := by decide +kernel

private theorem block20_3 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1304+j.val)) = true := by decide +kernel

private theorem block20_4 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1312+j.val)) = true := by decide +kernel

private theorem block20_5 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1320+j.val)) = true := by decide +kernel

private theorem block20_6 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1328+j.val)) = true := by decide +kernel

private theorem block20_7 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1336+j.val)) = true := by decide +kernel

private theorem block20 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1280+j.val)) = true := by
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
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1344+j.val)) = true := by decide +kernel

private theorem block21_1 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1352+j.val)) = true := by decide +kernel

private theorem block21_2 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1360+j.val)) = true := by decide +kernel

private theorem block21_3 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1368+j.val)) = true := by decide +kernel

private theorem block21_4 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1376+j.val)) = true := by decide +kernel

private theorem block21_5 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1384+j.val)) = true := by decide +kernel

private theorem block21_6 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1392+j.val)) = true := by decide +kernel

private theorem block21_7 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1400+j.val)) = true := by decide +kernel

private theorem block21 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1344+j.val)) = true := by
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
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1408+j.val)) = true := by decide +kernel

private theorem block22_1 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1416+j.val)) = true := by decide +kernel

private theorem block22_2 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1424+j.val)) = true := by decide +kernel

private theorem block22_3 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1432+j.val)) = true := by decide +kernel

private theorem block22_4 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1440+j.val)) = true := by decide +kernel

private theorem block22_5 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1448+j.val)) = true := by decide +kernel

private theorem block22_6 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1456+j.val)) = true := by decide +kernel

private theorem block22_7 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1464+j.val)) = true := by decide +kernel

private theorem block22 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1408+j.val)) = true := by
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
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1472+j.val)) = true := by decide +kernel

private theorem block23_1 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1480+j.val)) = true := by decide +kernel

private theorem block23_2 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1488+j.val)) = true := by decide +kernel

private theorem block23_3 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1496+j.val)) = true := by decide +kernel

private theorem block23_4 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1504+j.val)) = true := by decide +kernel

private theorem block23_5 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1512+j.val)) = true := by decide +kernel

private theorem block23_6 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1520+j.val)) = true := by decide +kernel

private theorem block23_7 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1528+j.val)) = true := by decide +kernel

private theorem block23 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1472+j.val)) = true := by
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
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1536+j.val)) = true := by decide +kernel

private theorem block24_1 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1544+j.val)) = true := by decide +kernel

private theorem block24_2 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1552+j.val)) = true := by decide +kernel

private theorem block24_3 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1560+j.val)) = true := by decide +kernel

private theorem block24_4 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1568+j.val)) = true := by decide +kernel

private theorem block24_5 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1576+j.val)) = true := by decide +kernel

private theorem block24_6 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1584+j.val)) = true := by decide +kernel

private theorem block24_7 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1592+j.val)) = true := by decide +kernel

private theorem block24 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1536+j.val)) = true := by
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
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1600+j.val)) = true := by decide +kernel

private theorem block25_1 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1608+j.val)) = true := by decide +kernel

private theorem block25_2 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1616+j.val)) = true := by decide +kernel

private theorem block25_3 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1624+j.val)) = true := by decide +kernel

private theorem block25_4 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1632+j.val)) = true := by decide +kernel

private theorem block25_5 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1640+j.val)) = true := by decide +kernel

private theorem block25_6 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1648+j.val)) = true := by decide +kernel

private theorem block25_7 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1656+j.val)) = true := by decide +kernel

private theorem block25 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1600+j.val)) = true := by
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
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1664+j.val)) = true := by decide +kernel

private theorem block26_1 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1672+j.val)) = true := by decide +kernel

private theorem block26_2 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1680+j.val)) = true := by decide +kernel

private theorem block26_3 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1688+j.val)) = true := by decide +kernel

private theorem block26_4 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1696+j.val)) = true := by decide +kernel

private theorem block26_5 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1704+j.val)) = true := by decide +kernel

private theorem block26_6 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1712+j.val)) = true := by decide +kernel

private theorem block26_7 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1720+j.val)) = true := by decide +kernel

private theorem block26 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1664+j.val)) = true := by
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
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1728+j.val)) = true := by decide +kernel

private theorem block27_1 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1736+j.val)) = true := by decide +kernel

private theorem block27_2 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1744+j.val)) = true := by decide +kernel

private theorem block27_3 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1752+j.val)) = true := by decide +kernel

private theorem block27_4 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1760+j.val)) = true := by decide +kernel

private theorem block27_5 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1768+j.val)) = true := by decide +kernel

private theorem block27_6 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1776+j.val)) = true := by decide +kernel

private theorem block27_7 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1784+j.val)) = true := by decide +kernel

private theorem block27 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1728+j.val)) = true := by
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
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1792+j.val)) = true := by decide +kernel

private theorem block28_1 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1800+j.val)) = true := by decide +kernel

private theorem block28_2 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1808+j.val)) = true := by decide +kernel

private theorem block28_3 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1816+j.val)) = true := by decide +kernel

private theorem block28_4 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1824+j.val)) = true := by decide +kernel

private theorem block28_5 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1832+j.val)) = true := by decide +kernel

private theorem block28_6 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1840+j.val)) = true := by decide +kernel

private theorem block28_7 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1848+j.val)) = true := by decide +kernel

private theorem block28 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1792+j.val)) = true := by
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
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1856+j.val)) = true := by decide +kernel

private theorem block29_1 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1864+j.val)) = true := by decide +kernel

private theorem block29_2 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1872+j.val)) = true := by decide +kernel

private theorem block29_3 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1880+j.val)) = true := by decide +kernel

private theorem block29_4 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1888+j.val)) = true := by decide +kernel

private theorem block29_5 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1896+j.val)) = true := by decide +kernel

private theorem block29_6 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1904+j.val)) = true := by decide +kernel

private theorem block29_7 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1912+j.val)) = true := by decide +kernel

private theorem block29 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1856+j.val)) = true := by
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
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1920+j.val)) = true := by decide +kernel

private theorem block30_1 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1928+j.val)) = true := by decide +kernel

private theorem block30_2 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1936+j.val)) = true := by decide +kernel

private theorem block30_3 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1944+j.val)) = true := by decide +kernel

private theorem block30_4 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1952+j.val)) = true := by decide +kernel

private theorem block30_5 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1960+j.val)) = true := by decide +kernel

private theorem block30_6 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1968+j.val)) = true := by decide +kernel

private theorem block30_7 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1976+j.val)) = true := by decide +kernel

private theorem block30 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1920+j.val)) = true := by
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
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1984+j.val)) = true := by decide +kernel

private theorem block31_1 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1992+j.val)) = true := by decide +kernel

private theorem block31_2 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (2000+j.val)) = true := by decide +kernel

private theorem block31_3 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (2008+j.val)) = true := by decide +kernel

private theorem block31_4 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (2016+j.val)) = true := by decide +kernel

private theorem block31_5 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (2024+j.val)) = true := by decide +kernel

private theorem block31_6 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (2032+j.val)) = true := by decide +kernel

private theorem block31_7 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (2040+j.val)) = true := by decide +kernel

private theorem block31 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1984+j.val)) = true := by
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
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (2048+j.val)) = true := by decide +kernel

private theorem block32_1 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (2056+j.val)) = true := by decide +kernel

private theorem block32_2 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (2064+j.val)) = true := by decide +kernel

private theorem block32_3 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (2072+j.val)) = true := by decide +kernel

private theorem block32_4 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (2080+j.val)) = true := by decide +kernel

private theorem block32_5 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (2088+j.val)) = true := by decide +kernel

private theorem block32_6 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (2096+j.val)) = true := by decide +kernel

private theorem block32_7 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (2104+j.val)) = true := by decide +kernel

private theorem block32 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (2048+j.val)) = true := by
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
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (2112+j.val)) = true := by decide +kernel

private theorem block33_1 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (2120+j.val)) = true := by decide +kernel

private theorem block33_2 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (2128+j.val)) = true := by decide +kernel

private theorem block33_3 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (2136+j.val)) = true := by decide +kernel

private theorem block33_4 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (2144+j.val)) = true := by decide +kernel

private theorem block33_5 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (2152+j.val)) = true := by decide +kernel

private theorem block33_6 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (2160+j.val)) = true := by decide +kernel

private theorem block33_7 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (2168+j.val)) = true := by decide +kernel

private theorem block33 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (2112+j.val)) = true := by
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
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (2176+j.val)) = true := by decide +kernel

private theorem block34_1 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (2184+j.val)) = true := by decide +kernel

private theorem block34_2 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (2192+j.val)) = true := by decide +kernel

private theorem block34_3 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (2200+j.val)) = true := by decide +kernel

private theorem block34_4 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (2208+j.val)) = true := by decide +kernel

private theorem block34_5 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (2216+j.val)) = true := by decide +kernel

private theorem block34_6 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (2224+j.val)) = true := by decide +kernel

private theorem block34_7 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (2232+j.val)) = true := by decide +kernel

private theorem block34 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (2176+j.val)) = true := by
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
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (2240+j.val)) = true := by decide +kernel

private theorem block35_1 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (2248+j.val)) = true := by decide +kernel

private theorem block35_2 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (2256+j.val)) = true := by decide +kernel

private theorem block35_3 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (2264+j.val)) = true := by decide +kernel

private theorem block35_4 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (2272+j.val)) = true := by decide +kernel

private theorem block35_5 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (2280+j.val)) = true := by decide +kernel

private theorem block35_6 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (2288+j.val)) = true := by decide +kernel

private theorem block35_7 : ∀ j : Fin 8,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (2296+j.val)) = true := by decide +kernel

private theorem block35 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (2240+j.val)) = true := by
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

theorem gamma47B_step_checked : ∀ i : Fin 2256, checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) i = true := by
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
