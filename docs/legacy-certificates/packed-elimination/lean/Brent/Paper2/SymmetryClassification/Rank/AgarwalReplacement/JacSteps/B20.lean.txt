import Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacTrace
import Brent.Paper2.Rank.CheckBlocks

namespace Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacCert
open Brent.PackedRank
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem step_20_0 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1280+j.val)) = true := by decide +kernel

private theorem step_20_1 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1288+j.val)) = true := by decide +kernel

private theorem step_20_2 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1296+j.val)) = true := by decide +kernel

private theorem step_20_3 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1304+j.val)) = true := by decide +kernel

private theorem step_20_4 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1312+j.val)) = true := by decide +kernel

private theorem step_20_5 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1320+j.val)) = true := by decide +kernel

private theorem step_20_6 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1328+j.val)) = true := by decide +kernel

private theorem step_20_7 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1336+j.val)) = true := by decide +kernel

theorem step_block_20 : ∀ j : Fin 64,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1280+j.val)) = true := by
  apply RankWitness.all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k
  · intro j
    have hj : (Fin.ofNat 64 (0+j.val)).val = 0+j.val := by
      change (0+j.val)%64 = 0+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_20_0 j
  · intro j
    have hj : (Fin.ofNat 64 (8+j.val)).val = 8+j.val := by
      change (8+j.val)%64 = 8+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_20_1 j
  · intro j
    have hj : (Fin.ofNat 64 (16+j.val)).val = 16+j.val := by
      change (16+j.val)%64 = 16+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_20_2 j
  · intro j
    have hj : (Fin.ofNat 64 (24+j.val)).val = 24+j.val := by
      change (24+j.val)%64 = 24+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_20_3 j
  · intro j
    have hj : (Fin.ofNat 64 (32+j.val)).val = 32+j.val := by
      change (32+j.val)%64 = 32+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_20_4 j
  · intro j
    have hj : (Fin.ofNat 64 (40+j.val)).val = 40+j.val := by
      change (40+j.val)%64 = 40+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_20_5 j
  · intro j
    have hj : (Fin.ofNat 64 (48+j.val)).val = 48+j.val := by
      change (48+j.val)%64 = 48+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_20_6 j
  · intro j
    have hj : (Fin.ofNat 64 (56+j.val)).val = 56+j.val := by
      change (56+j.val)%64 = 56+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_20_7 j

private theorem step_21_0 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1344+j.val)) = true := by decide +kernel

private theorem step_21_1 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1352+j.val)) = true := by decide +kernel

private theorem step_21_2 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1360+j.val)) = true := by decide +kernel

private theorem step_21_3 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1368+j.val)) = true := by decide +kernel

private theorem step_21_4 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1376+j.val)) = true := by decide +kernel

private theorem step_21_5 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1384+j.val)) = true := by decide +kernel

private theorem step_21_6 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1392+j.val)) = true := by decide +kernel

private theorem step_21_7 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1400+j.val)) = true := by decide +kernel

theorem step_block_21 : ∀ j : Fin 64,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1344+j.val)) = true := by
  apply RankWitness.all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k
  · intro j
    have hj : (Fin.ofNat 64 (0+j.val)).val = 0+j.val := by
      change (0+j.val)%64 = 0+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_21_0 j
  · intro j
    have hj : (Fin.ofNat 64 (8+j.val)).val = 8+j.val := by
      change (8+j.val)%64 = 8+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_21_1 j
  · intro j
    have hj : (Fin.ofNat 64 (16+j.val)).val = 16+j.val := by
      change (16+j.val)%64 = 16+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_21_2 j
  · intro j
    have hj : (Fin.ofNat 64 (24+j.val)).val = 24+j.val := by
      change (24+j.val)%64 = 24+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_21_3 j
  · intro j
    have hj : (Fin.ofNat 64 (32+j.val)).val = 32+j.val := by
      change (32+j.val)%64 = 32+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_21_4 j
  · intro j
    have hj : (Fin.ofNat 64 (40+j.val)).val = 40+j.val := by
      change (40+j.val)%64 = 40+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_21_5 j
  · intro j
    have hj : (Fin.ofNat 64 (48+j.val)).val = 48+j.val := by
      change (48+j.val)%64 = 48+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_21_6 j
  · intro j
    have hj : (Fin.ofNat 64 (56+j.val)).val = 56+j.val := by
      change (56+j.val)%64 = 56+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_21_7 j

private theorem step_22_0 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1408+j.val)) = true := by decide +kernel

private theorem step_22_1 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1416+j.val)) = true := by decide +kernel

private theorem step_22_2 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1424+j.val)) = true := by decide +kernel

private theorem step_22_3 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1432+j.val)) = true := by decide +kernel

private theorem step_22_4 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1440+j.val)) = true := by decide +kernel

private theorem step_22_5 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1448+j.val)) = true := by decide +kernel

private theorem step_22_6 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1456+j.val)) = true := by decide +kernel

private theorem step_22_7 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1464+j.val)) = true := by decide +kernel

theorem step_block_22 : ∀ j : Fin 64,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1408+j.val)) = true := by
  apply RankWitness.all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k
  · intro j
    have hj : (Fin.ofNat 64 (0+j.val)).val = 0+j.val := by
      change (0+j.val)%64 = 0+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_22_0 j
  · intro j
    have hj : (Fin.ofNat 64 (8+j.val)).val = 8+j.val := by
      change (8+j.val)%64 = 8+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_22_1 j
  · intro j
    have hj : (Fin.ofNat 64 (16+j.val)).val = 16+j.val := by
      change (16+j.val)%64 = 16+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_22_2 j
  · intro j
    have hj : (Fin.ofNat 64 (24+j.val)).val = 24+j.val := by
      change (24+j.val)%64 = 24+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_22_3 j
  · intro j
    have hj : (Fin.ofNat 64 (32+j.val)).val = 32+j.val := by
      change (32+j.val)%64 = 32+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_22_4 j
  · intro j
    have hj : (Fin.ofNat 64 (40+j.val)).val = 40+j.val := by
      change (40+j.val)%64 = 40+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_22_5 j
  · intro j
    have hj : (Fin.ofNat 64 (48+j.val)).val = 48+j.val := by
      change (48+j.val)%64 = 48+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_22_6 j
  · intro j
    have hj : (Fin.ofNat 64 (56+j.val)).val = 56+j.val := by
      change (56+j.val)%64 = 56+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_22_7 j

private theorem step_23_0 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1472+j.val)) = true := by decide +kernel

private theorem step_23_1 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1480+j.val)) = true := by decide +kernel

private theorem step_23_2 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1488+j.val)) = true := by decide +kernel

private theorem step_23_3 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1496+j.val)) = true := by decide +kernel

private theorem step_23_4 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1504+j.val)) = true := by decide +kernel

private theorem step_23_5 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1512+j.val)) = true := by decide +kernel

private theorem step_23_6 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1520+j.val)) = true := by decide +kernel

private theorem step_23_7 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1528+j.val)) = true := by decide +kernel

theorem step_block_23 : ∀ j : Fin 64,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1472+j.val)) = true := by
  apply RankWitness.all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k
  · intro j
    have hj : (Fin.ofNat 64 (0+j.val)).val = 0+j.val := by
      change (0+j.val)%64 = 0+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_23_0 j
  · intro j
    have hj : (Fin.ofNat 64 (8+j.val)).val = 8+j.val := by
      change (8+j.val)%64 = 8+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_23_1 j
  · intro j
    have hj : (Fin.ofNat 64 (16+j.val)).val = 16+j.val := by
      change (16+j.val)%64 = 16+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_23_2 j
  · intro j
    have hj : (Fin.ofNat 64 (24+j.val)).val = 24+j.val := by
      change (24+j.val)%64 = 24+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_23_3 j
  · intro j
    have hj : (Fin.ofNat 64 (32+j.val)).val = 32+j.val := by
      change (32+j.val)%64 = 32+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_23_4 j
  · intro j
    have hj : (Fin.ofNat 64 (40+j.val)).val = 40+j.val := by
      change (40+j.val)%64 = 40+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_23_5 j
  · intro j
    have hj : (Fin.ofNat 64 (48+j.val)).val = 48+j.val := by
      change (48+j.val)%64 = 48+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_23_6 j
  · intro j
    have hj : (Fin.ofNat 64 (56+j.val)).val = 56+j.val := by
      change (56+j.val)%64 = 56+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_23_7 j

end Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacCert
