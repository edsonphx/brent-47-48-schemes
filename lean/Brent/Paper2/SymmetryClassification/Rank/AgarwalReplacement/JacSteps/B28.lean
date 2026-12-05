import Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacTrace
import Brent.Paper2.Rank.CheckBlocks

namespace Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacCert
open Brent.PackedRank
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem step_28_0 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1792+j.val)) = true := by decide +kernel

private theorem step_28_1 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1800+j.val)) = true := by decide +kernel

private theorem step_28_2 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1808+j.val)) = true := by decide +kernel

private theorem step_28_3 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1816+j.val)) = true := by decide +kernel

private theorem step_28_4 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1824+j.val)) = true := by decide +kernel

private theorem step_28_5 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1832+j.val)) = true := by decide +kernel

private theorem step_28_6 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1840+j.val)) = true := by decide +kernel

private theorem step_28_7 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1848+j.val)) = true := by decide +kernel

theorem step_block_28 : ∀ j : Fin 64,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1792+j.val)) = true := by
  apply RankWitness.all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k
  · intro j
    have hj : (Fin.ofNat 64 (0+j.val)).val = 0+j.val := by
      change (0+j.val)%64 = 0+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_28_0 j
  · intro j
    have hj : (Fin.ofNat 64 (8+j.val)).val = 8+j.val := by
      change (8+j.val)%64 = 8+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_28_1 j
  · intro j
    have hj : (Fin.ofNat 64 (16+j.val)).val = 16+j.val := by
      change (16+j.val)%64 = 16+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_28_2 j
  · intro j
    have hj : (Fin.ofNat 64 (24+j.val)).val = 24+j.val := by
      change (24+j.val)%64 = 24+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_28_3 j
  · intro j
    have hj : (Fin.ofNat 64 (32+j.val)).val = 32+j.val := by
      change (32+j.val)%64 = 32+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_28_4 j
  · intro j
    have hj : (Fin.ofNat 64 (40+j.val)).val = 40+j.val := by
      change (40+j.val)%64 = 40+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_28_5 j
  · intro j
    have hj : (Fin.ofNat 64 (48+j.val)).val = 48+j.val := by
      change (48+j.val)%64 = 48+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_28_6 j
  · intro j
    have hj : (Fin.ofNat 64 (56+j.val)).val = 56+j.val := by
      change (56+j.val)%64 = 56+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_28_7 j

private theorem step_29_0 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1856+j.val)) = true := by decide +kernel

private theorem step_29_1 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1864+j.val)) = true := by decide +kernel

private theorem step_29_2 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1872+j.val)) = true := by decide +kernel

private theorem step_29_3 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1880+j.val)) = true := by decide +kernel

private theorem step_29_4 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1888+j.val)) = true := by decide +kernel

private theorem step_29_5 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1896+j.val)) = true := by decide +kernel

private theorem step_29_6 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1904+j.val)) = true := by decide +kernel

private theorem step_29_7 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1912+j.val)) = true := by decide +kernel

theorem step_block_29 : ∀ j : Fin 64,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1856+j.val)) = true := by
  apply RankWitness.all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k
  · intro j
    have hj : (Fin.ofNat 64 (0+j.val)).val = 0+j.val := by
      change (0+j.val)%64 = 0+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_29_0 j
  · intro j
    have hj : (Fin.ofNat 64 (8+j.val)).val = 8+j.val := by
      change (8+j.val)%64 = 8+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_29_1 j
  · intro j
    have hj : (Fin.ofNat 64 (16+j.val)).val = 16+j.val := by
      change (16+j.val)%64 = 16+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_29_2 j
  · intro j
    have hj : (Fin.ofNat 64 (24+j.val)).val = 24+j.val := by
      change (24+j.val)%64 = 24+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_29_3 j
  · intro j
    have hj : (Fin.ofNat 64 (32+j.val)).val = 32+j.val := by
      change (32+j.val)%64 = 32+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_29_4 j
  · intro j
    have hj : (Fin.ofNat 64 (40+j.val)).val = 40+j.val := by
      change (40+j.val)%64 = 40+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_29_5 j
  · intro j
    have hj : (Fin.ofNat 64 (48+j.val)).val = 48+j.val := by
      change (48+j.val)%64 = 48+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_29_6 j
  · intro j
    have hj : (Fin.ofNat 64 (56+j.val)).val = 56+j.val := by
      change (56+j.val)%64 = 56+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_29_7 j

private theorem step_30_0 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1920+j.val)) = true := by decide +kernel

private theorem step_30_1 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1928+j.val)) = true := by decide +kernel

private theorem step_30_2 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1936+j.val)) = true := by decide +kernel

private theorem step_30_3 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1944+j.val)) = true := by decide +kernel

private theorem step_30_4 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1952+j.val)) = true := by decide +kernel

private theorem step_30_5 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1960+j.val)) = true := by decide +kernel

private theorem step_30_6 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1968+j.val)) = true := by decide +kernel

private theorem step_30_7 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1976+j.val)) = true := by decide +kernel

theorem step_block_30 : ∀ j : Fin 64,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1920+j.val)) = true := by
  apply RankWitness.all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k
  · intro j
    have hj : (Fin.ofNat 64 (0+j.val)).val = 0+j.val := by
      change (0+j.val)%64 = 0+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_30_0 j
  · intro j
    have hj : (Fin.ofNat 64 (8+j.val)).val = 8+j.val := by
      change (8+j.val)%64 = 8+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_30_1 j
  · intro j
    have hj : (Fin.ofNat 64 (16+j.val)).val = 16+j.val := by
      change (16+j.val)%64 = 16+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_30_2 j
  · intro j
    have hj : (Fin.ofNat 64 (24+j.val)).val = 24+j.val := by
      change (24+j.val)%64 = 24+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_30_3 j
  · intro j
    have hj : (Fin.ofNat 64 (32+j.val)).val = 32+j.val := by
      change (32+j.val)%64 = 32+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_30_4 j
  · intro j
    have hj : (Fin.ofNat 64 (40+j.val)).val = 40+j.val := by
      change (40+j.val)%64 = 40+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_30_5 j
  · intro j
    have hj : (Fin.ofNat 64 (48+j.val)).val = 48+j.val := by
      change (48+j.val)%64 = 48+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_30_6 j
  · intro j
    have hj : (Fin.ofNat 64 (56+j.val)).val = 56+j.val := by
      change (56+j.val)%64 = 56+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_30_7 j

private theorem step_31_0 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1984+j.val)) = true := by decide +kernel

private theorem step_31_1 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1992+j.val)) = true := by decide +kernel

private theorem step_31_2 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (2000+j.val)) = true := by decide +kernel

private theorem step_31_3 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (2008+j.val)) = true := by decide +kernel

private theorem step_31_4 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (2016+j.val)) = true := by decide +kernel

private theorem step_31_5 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (2024+j.val)) = true := by decide +kernel

private theorem step_31_6 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (2032+j.val)) = true := by decide +kernel

private theorem step_31_7 : ∀ j : Fin 8,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (2040+j.val)) = true := by decide +kernel

theorem step_block_31 : ∀ j : Fin 64,
    checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace (Fin.ofNat 2304 (1984+j.val)) = true := by
  apply RankWitness.all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k
  · intro j
    have hj : (Fin.ofNat 64 (0+j.val)).val = 0+j.val := by
      change (0+j.val)%64 = 0+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_31_0 j
  · intro j
    have hj : (Fin.ofNat 64 (8+j.val)).val = 8+j.val := by
      change (8+j.val)%64 = 8+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_31_1 j
  · intro j
    have hj : (Fin.ofNat 64 (16+j.val)).val = 16+j.val := by
      change (16+j.val)%64 = 16+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_31_2 j
  · intro j
    have hj : (Fin.ofNat 64 (24+j.val)).val = 24+j.val := by
      change (24+j.val)%64 = 24+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_31_3 j
  · intro j
    have hj : (Fin.ofNat 64 (32+j.val)).val = 32+j.val := by
      change (32+j.val)%64 = 32+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_31_4 j
  · intro j
    have hj : (Fin.ofNat 64 (40+j.val)).val = 40+j.val := by
      change (40+j.val)%64 = 40+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_31_5 j
  · intro j
    have hj : (Fin.ofNat 64 (48+j.val)).val = 48+j.val := by
      change (48+j.val)%64 = 48+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_31_6 j
  · intro j
    have hj : (Fin.ofNat 64 (56+j.val)).val = 56+j.val := by
      change (56+j.val)%64 = 56+j.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj]
    simpa only [← Nat.add_assoc] using step_31_7 j

end Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacCert
