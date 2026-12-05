import Brent.Paper2.RestrictedTangents.External.QuarterKernelData

namespace Brent.Paper2.RestrictedTangents.External.QuarterKernel
open Brent.Paper2.RankWitness
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem transpose_block_0 : ∀ j : Fin 64,
    transposeCheck (Fin.ofNat 2304 (0+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem transpose_block_1 : ∀ j : Fin 64,
    transposeCheck (Fin.ofNat 2304 (64+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem transpose_block_2 : ∀ j : Fin 64,
    transposeCheck (Fin.ofNat 2304 (128+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem transpose_block_3 : ∀ j : Fin 64,
    transposeCheck (Fin.ofNat 2304 (192+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem transpose_block_4 : ∀ j : Fin 64,
    transposeCheck (Fin.ofNat 2304 (256+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem transpose_block_5 : ∀ j : Fin 64,
    transposeCheck (Fin.ofNat 2304 (320+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem transpose_block_6 : ∀ j : Fin 64,
    transposeCheck (Fin.ofNat 2304 (384+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem transpose_block_7 : ∀ j : Fin 64,
    transposeCheck (Fin.ofNat 2304 (448+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem transpose_block_8 : ∀ j : Fin 64,
    transposeCheck (Fin.ofNat 2304 (512+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem transpose_block_9 : ∀ j : Fin 64,
    transposeCheck (Fin.ofNat 2304 (576+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem transpose_block_10 : ∀ j : Fin 64,
    transposeCheck (Fin.ofNat 2304 (640+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem transpose_block_11 : ∀ j : Fin 64,
    transposeCheck (Fin.ofNat 2304 (704+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem transpose_block_12 : ∀ j : Fin 64,
    transposeCheck (Fin.ofNat 2304 (768+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem transpose_block_13 : ∀ j : Fin 64,
    transposeCheck (Fin.ofNat 2304 (832+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem transpose_block_14 : ∀ j : Fin 64,
    transposeCheck (Fin.ofNat 2304 (896+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem transpose_block_15 : ∀ j : Fin 64,
    transposeCheck (Fin.ofNat 2304 (960+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem transpose_block_16 : ∀ j : Fin 64,
    transposeCheck (Fin.ofNat 2304 (1024+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem transpose_block_17 : ∀ j : Fin 64,
    transposeCheck (Fin.ofNat 2304 (1088+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem transpose_block_18 : ∀ j : Fin 64,
    transposeCheck (Fin.ofNat 2304 (1152+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem transpose_block_19 : ∀ j : Fin 64,
    transposeCheck (Fin.ofNat 2304 (1216+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem transpose_block_20 : ∀ j : Fin 64,
    transposeCheck (Fin.ofNat 2304 (1280+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem transpose_block_21 : ∀ j : Fin 64,
    transposeCheck (Fin.ofNat 2304 (1344+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem transpose_block_22 : ∀ j : Fin 64,
    transposeCheck (Fin.ofNat 2304 (1408+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem transpose_block_23 : ∀ j : Fin 64,
    transposeCheck (Fin.ofNat 2304 (1472+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem transpose_block_24 : ∀ j : Fin 64,
    transposeCheck (Fin.ofNat 2304 (1536+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem transpose_block_25 : ∀ j : Fin 64,
    transposeCheck (Fin.ofNat 2304 (1600+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem transpose_block_26 : ∀ j : Fin 64,
    transposeCheck (Fin.ofNat 2304 (1664+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem transpose_block_27 : ∀ j : Fin 64,
    transposeCheck (Fin.ofNat 2304 (1728+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem transpose_block_28 : ∀ j : Fin 64,
    transposeCheck (Fin.ofNat 2304 (1792+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem transpose_block_29 : ∀ j : Fin 64,
    transposeCheck (Fin.ofNat 2304 (1856+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem transpose_block_30 : ∀ j : Fin 64,
    transposeCheck (Fin.ofNat 2304 (1920+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem transpose_block_31 : ∀ j : Fin 64,
    transposeCheck (Fin.ofNat 2304 (1984+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem transpose_block_32 : ∀ j : Fin 64,
    transposeCheck (Fin.ofNat 2304 (2048+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem transpose_block_33 : ∀ j : Fin 64,
    transposeCheck (Fin.ofNat 2304 (2112+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem transpose_block_34 : ∀ j : Fin 64,
    transposeCheck (Fin.ofNat 2304 (2176+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem transpose_block_35 : ∀ j : Fin 64,
    transposeCheck (Fin.ofNat 2304 (2240+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

end Brent.Paper2.RestrictedTangents.External.QuarterKernel
