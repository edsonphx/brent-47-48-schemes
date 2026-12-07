import Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.KerTrace
import Brent.Paper2.Rank.CheckBlocks

namespace Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.KerCert
open Brent.PackedRank
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem step_0_0 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.kerOriginal trace (Fin.ofNat 151 (0+j.val)) = true := by decide +kernel

private theorem step_0_1 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.kerOriginal trace (Fin.ofNat 151 (8+j.val)) = true := by decide +kernel

private theorem step_0_2 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.kerOriginal trace (Fin.ofNat 151 (16+j.val)) = true := by decide +kernel

private theorem step_0_3 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.kerOriginal trace (Fin.ofNat 151 (24+j.val)) = true := by decide +kernel

private theorem step_0_4 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.kerOriginal trace (Fin.ofNat 151 (32+j.val)) = true := by decide +kernel

private theorem step_0_5 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.kerOriginal trace (Fin.ofNat 151 (40+j.val)) = true := by decide +kernel

private theorem step_0_6 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.kerOriginal trace (Fin.ofNat 151 (48+j.val)) = true := by decide +kernel

private theorem step_0_7 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.kerOriginal trace (Fin.ofNat 151 (56+j.val)) = true := by decide +kernel

theorem step_block_0 : ∀ j : Fin 64,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.kerOriginal trace (Fin.ofNat 151 (0+j.val)) = true := by
  apply RankWitness.all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k
  · intro j
    have hj : (Fin.ofNat 64 (0+j.val)).val = 0+j.val := by
      change (0+j.val)%64 = 0+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_0_0 j
  · intro j
    have hj : (Fin.ofNat 64 (8+j.val)).val = 8+j.val := by
      change (8+j.val)%64 = 8+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_0_1 j
  · intro j
    have hj : (Fin.ofNat 64 (16+j.val)).val = 16+j.val := by
      change (16+j.val)%64 = 16+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_0_2 j
  · intro j
    have hj : (Fin.ofNat 64 (24+j.val)).val = 24+j.val := by
      change (24+j.val)%64 = 24+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_0_3 j
  · intro j
    have hj : (Fin.ofNat 64 (32+j.val)).val = 32+j.val := by
      change (32+j.val)%64 = 32+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_0_4 j
  · intro j
    have hj : (Fin.ofNat 64 (40+j.val)).val = 40+j.val := by
      change (40+j.val)%64 = 40+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_0_5 j
  · intro j
    have hj : (Fin.ofNat 64 (48+j.val)).val = 48+j.val := by
      change (48+j.val)%64 = 48+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_0_6 j
  · intro j
    have hj : (Fin.ofNat 64 (56+j.val)).val = 56+j.val := by
      change (56+j.val)%64 = 56+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_0_7 j

private theorem step_1_0 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.kerOriginal trace (Fin.ofNat 151 (64+j.val)) = true := by decide +kernel

private theorem step_1_1 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.kerOriginal trace (Fin.ofNat 151 (72+j.val)) = true := by decide +kernel

private theorem step_1_2 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.kerOriginal trace (Fin.ofNat 151 (80+j.val)) = true := by decide +kernel

private theorem step_1_3 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.kerOriginal trace (Fin.ofNat 151 (88+j.val)) = true := by decide +kernel

private theorem step_1_4 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.kerOriginal trace (Fin.ofNat 151 (96+j.val)) = true := by decide +kernel

private theorem step_1_5 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.kerOriginal trace (Fin.ofNat 151 (104+j.val)) = true := by decide +kernel

private theorem step_1_6 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.kerOriginal trace (Fin.ofNat 151 (112+j.val)) = true := by decide +kernel

private theorem step_1_7 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.kerOriginal trace (Fin.ofNat 151 (120+j.val)) = true := by decide +kernel

theorem step_block_1 : ∀ j : Fin 64,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.kerOriginal trace (Fin.ofNat 151 (64+j.val)) = true := by
  apply RankWitness.all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k
  · intro j
    have hj : (Fin.ofNat 64 (0+j.val)).val = 0+j.val := by
      change (0+j.val)%64 = 0+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_1_0 j
  · intro j
    have hj : (Fin.ofNat 64 (8+j.val)).val = 8+j.val := by
      change (8+j.val)%64 = 8+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_1_1 j
  · intro j
    have hj : (Fin.ofNat 64 (16+j.val)).val = 16+j.val := by
      change (16+j.val)%64 = 16+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_1_2 j
  · intro j
    have hj : (Fin.ofNat 64 (24+j.val)).val = 24+j.val := by
      change (24+j.val)%64 = 24+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_1_3 j
  · intro j
    have hj : (Fin.ofNat 64 (32+j.val)).val = 32+j.val := by
      change (32+j.val)%64 = 32+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_1_4 j
  · intro j
    have hj : (Fin.ofNat 64 (40+j.val)).val = 40+j.val := by
      change (40+j.val)%64 = 40+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_1_5 j
  · intro j
    have hj : (Fin.ofNat 64 (48+j.val)).val = 48+j.val := by
      change (48+j.val)%64 = 48+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_1_6 j
  · intro j
    have hj : (Fin.ofNat 64 (56+j.val)).val = 56+j.val := by
      change (56+j.val)%64 = 56+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_1_7 j

private theorem step_2_0 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.kerOriginal trace (Fin.ofNat 151 (128+j.val)) = true := by decide +kernel

private theorem step_2_1 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.kerOriginal trace (Fin.ofNat 151 (136+j.val)) = true := by decide +kernel

private theorem step_2_2 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.kerOriginal trace (Fin.ofNat 151 (144+j.val)) = true := by decide +kernel

private theorem step_2_3 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.kerOriginal trace (Fin.ofNat 151 (152+j.val)) = true := by decide +kernel

private theorem step_2_4 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.kerOriginal trace (Fin.ofNat 151 (160+j.val)) = true := by decide +kernel

private theorem step_2_5 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.kerOriginal trace (Fin.ofNat 151 (168+j.val)) = true := by decide +kernel

private theorem step_2_6 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.kerOriginal trace (Fin.ofNat 151 (176+j.val)) = true := by decide +kernel

private theorem step_2_7 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.kerOriginal trace (Fin.ofNat 151 (184+j.val)) = true := by decide +kernel

theorem step_block_2 : ∀ j : Fin 64,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.kerOriginal trace (Fin.ofNat 151 (128+j.val)) = true := by
  apply RankWitness.all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k
  · intro j
    have hj : (Fin.ofNat 64 (0+j.val)).val = 0+j.val := by
      change (0+j.val)%64 = 0+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_2_0 j
  · intro j
    have hj : (Fin.ofNat 64 (8+j.val)).val = 8+j.val := by
      change (8+j.val)%64 = 8+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_2_1 j
  · intro j
    have hj : (Fin.ofNat 64 (16+j.val)).val = 16+j.val := by
      change (16+j.val)%64 = 16+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_2_2 j
  · intro j
    have hj : (Fin.ofNat 64 (24+j.val)).val = 24+j.val := by
      change (24+j.val)%64 = 24+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_2_3 j
  · intro j
    have hj : (Fin.ofNat 64 (32+j.val)).val = 32+j.val := by
      change (32+j.val)%64 = 32+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_2_4 j
  · intro j
    have hj : (Fin.ofNat 64 (40+j.val)).val = 40+j.val := by
      change (40+j.val)%64 = 40+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_2_5 j
  · intro j
    have hj : (Fin.ofNat 64 (48+j.val)).val = 48+j.val := by
      change (48+j.val)%64 = 48+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_2_6 j
  · intro j
    have hj : (Fin.ofNat 64 (56+j.val)).val = 56+j.val := by
      change (56+j.val)%64 = 56+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_2_7 j

end Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.KerCert
