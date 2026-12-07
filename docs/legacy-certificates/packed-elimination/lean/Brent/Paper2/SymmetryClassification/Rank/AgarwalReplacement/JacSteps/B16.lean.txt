import Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacTrace
import Brent.Paper2.Rank.CheckBlocks

namespace Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacCert
open Brent.PackedRank
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem step_16_0 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1024+j.val)) = true := by decide +kernel

private theorem step_16_1 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1032+j.val)) = true := by decide +kernel

private theorem step_16_2 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1040+j.val)) = true := by decide +kernel

private theorem step_16_3 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1048+j.val)) = true := by decide +kernel

private theorem step_16_4 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1056+j.val)) = true := by decide +kernel

private theorem step_16_5 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1064+j.val)) = true := by decide +kernel

private theorem step_16_6 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1072+j.val)) = true := by decide +kernel

private theorem step_16_7 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1080+j.val)) = true := by decide +kernel

theorem step_block_16 : ∀ j : Fin 64,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1024+j.val)) = true := by
  apply RankWitness.all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k
  · intro j
    have hj : (Fin.ofNat 64 (0+j.val)).val = 0+j.val := by
      change (0+j.val)%64 = 0+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_16_0 j
  · intro j
    have hj : (Fin.ofNat 64 (8+j.val)).val = 8+j.val := by
      change (8+j.val)%64 = 8+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_16_1 j
  · intro j
    have hj : (Fin.ofNat 64 (16+j.val)).val = 16+j.val := by
      change (16+j.val)%64 = 16+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_16_2 j
  · intro j
    have hj : (Fin.ofNat 64 (24+j.val)).val = 24+j.val := by
      change (24+j.val)%64 = 24+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_16_3 j
  · intro j
    have hj : (Fin.ofNat 64 (32+j.val)).val = 32+j.val := by
      change (32+j.val)%64 = 32+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_16_4 j
  · intro j
    have hj : (Fin.ofNat 64 (40+j.val)).val = 40+j.val := by
      change (40+j.val)%64 = 40+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_16_5 j
  · intro j
    have hj : (Fin.ofNat 64 (48+j.val)).val = 48+j.val := by
      change (48+j.val)%64 = 48+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_16_6 j
  · intro j
    have hj : (Fin.ofNat 64 (56+j.val)).val = 56+j.val := by
      change (56+j.val)%64 = 56+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_16_7 j

private theorem step_17_0 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1088+j.val)) = true := by decide +kernel

private theorem step_17_1 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1096+j.val)) = true := by decide +kernel

private theorem step_17_2 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1104+j.val)) = true := by decide +kernel

private theorem step_17_3 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1112+j.val)) = true := by decide +kernel

private theorem step_17_4 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1120+j.val)) = true := by decide +kernel

private theorem step_17_5 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1128+j.val)) = true := by decide +kernel

private theorem step_17_6 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1136+j.val)) = true := by decide +kernel

private theorem step_17_7 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1144+j.val)) = true := by decide +kernel

theorem step_block_17 : ∀ j : Fin 64,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1088+j.val)) = true := by
  apply RankWitness.all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k
  · intro j
    have hj : (Fin.ofNat 64 (0+j.val)).val = 0+j.val := by
      change (0+j.val)%64 = 0+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_17_0 j
  · intro j
    have hj : (Fin.ofNat 64 (8+j.val)).val = 8+j.val := by
      change (8+j.val)%64 = 8+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_17_1 j
  · intro j
    have hj : (Fin.ofNat 64 (16+j.val)).val = 16+j.val := by
      change (16+j.val)%64 = 16+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_17_2 j
  · intro j
    have hj : (Fin.ofNat 64 (24+j.val)).val = 24+j.val := by
      change (24+j.val)%64 = 24+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_17_3 j
  · intro j
    have hj : (Fin.ofNat 64 (32+j.val)).val = 32+j.val := by
      change (32+j.val)%64 = 32+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_17_4 j
  · intro j
    have hj : (Fin.ofNat 64 (40+j.val)).val = 40+j.val := by
      change (40+j.val)%64 = 40+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_17_5 j
  · intro j
    have hj : (Fin.ofNat 64 (48+j.val)).val = 48+j.val := by
      change (48+j.val)%64 = 48+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_17_6 j
  · intro j
    have hj : (Fin.ofNat 64 (56+j.val)).val = 56+j.val := by
      change (56+j.val)%64 = 56+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_17_7 j

private theorem step_18_0 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1152+j.val)) = true := by decide +kernel

private theorem step_18_1 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1160+j.val)) = true := by decide +kernel

private theorem step_18_2 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1168+j.val)) = true := by decide +kernel

private theorem step_18_3 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1176+j.val)) = true := by decide +kernel

private theorem step_18_4 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1184+j.val)) = true := by decide +kernel

private theorem step_18_5 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1192+j.val)) = true := by decide +kernel

private theorem step_18_6 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1200+j.val)) = true := by decide +kernel

private theorem step_18_7 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1208+j.val)) = true := by decide +kernel

theorem step_block_18 : ∀ j : Fin 64,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1152+j.val)) = true := by
  apply RankWitness.all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k
  · intro j
    have hj : (Fin.ofNat 64 (0+j.val)).val = 0+j.val := by
      change (0+j.val)%64 = 0+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_18_0 j
  · intro j
    have hj : (Fin.ofNat 64 (8+j.val)).val = 8+j.val := by
      change (8+j.val)%64 = 8+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_18_1 j
  · intro j
    have hj : (Fin.ofNat 64 (16+j.val)).val = 16+j.val := by
      change (16+j.val)%64 = 16+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_18_2 j
  · intro j
    have hj : (Fin.ofNat 64 (24+j.val)).val = 24+j.val := by
      change (24+j.val)%64 = 24+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_18_3 j
  · intro j
    have hj : (Fin.ofNat 64 (32+j.val)).val = 32+j.val := by
      change (32+j.val)%64 = 32+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_18_4 j
  · intro j
    have hj : (Fin.ofNat 64 (40+j.val)).val = 40+j.val := by
      change (40+j.val)%64 = 40+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_18_5 j
  · intro j
    have hj : (Fin.ofNat 64 (48+j.val)).val = 48+j.val := by
      change (48+j.val)%64 = 48+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_18_6 j
  · intro j
    have hj : (Fin.ofNat 64 (56+j.val)).val = 56+j.val := by
      change (56+j.val)%64 = 56+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_18_7 j

private theorem step_19_0 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1216+j.val)) = true := by decide +kernel

private theorem step_19_1 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1224+j.val)) = true := by decide +kernel

private theorem step_19_2 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1232+j.val)) = true := by decide +kernel

private theorem step_19_3 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1240+j.val)) = true := by decide +kernel

private theorem step_19_4 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1248+j.val)) = true := by decide +kernel

private theorem step_19_5 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1256+j.val)) = true := by decide +kernel

private theorem step_19_6 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1264+j.val)) = true := by decide +kernel

private theorem step_19_7 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1272+j.val)) = true := by decide +kernel

theorem step_block_19 : ∀ j : Fin 64,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1216+j.val)) = true := by
  apply RankWitness.all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k
  · intro j
    have hj : (Fin.ofNat 64 (0+j.val)).val = 0+j.val := by
      change (0+j.val)%64 = 0+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_19_0 j
  · intro j
    have hj : (Fin.ofNat 64 (8+j.val)).val = 8+j.val := by
      change (8+j.val)%64 = 8+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_19_1 j
  · intro j
    have hj : (Fin.ofNat 64 (16+j.val)).val = 16+j.val := by
      change (16+j.val)%64 = 16+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_19_2 j
  · intro j
    have hj : (Fin.ofNat 64 (24+j.val)).val = 24+j.val := by
      change (24+j.val)%64 = 24+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_19_3 j
  · intro j
    have hj : (Fin.ofNat 64 (32+j.val)).val = 32+j.val := by
      change (32+j.val)%64 = 32+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_19_4 j
  · intro j
    have hj : (Fin.ofNat 64 (40+j.val)).val = 40+j.val := by
      change (40+j.val)%64 = 40+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_19_5 j
  · intro j
    have hj : (Fin.ofNat 64 (48+j.val)).val = 48+j.val := by
      change (48+j.val)%64 = 48+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_19_6 j
  · intro j
    have hj : (Fin.ofNat 64 (56+j.val)).val = 56+j.val := by
      change (56+j.val)%64 = 56+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_19_7 j

end Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacCert
