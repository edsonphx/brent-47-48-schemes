import Brent.Paper2.RestrictedTangents.External.QuarterKernelData

namespace Brent.Paper2.RestrictedTangents.External.QuarterKernel
open Brent.Paper2.RankWitness
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem product_block_0 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (0+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_1 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (64+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_2 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (128+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_3 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (192+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_4 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (256+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_5 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (320+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_6 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (384+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_7 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (448+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_8 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (512+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_9 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (576+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_10 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (640+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_11 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (704+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_12 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (768+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_13 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (832+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_14 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (896+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_15 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (960+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

end Brent.Paper2.RestrictedTangents.External.QuarterKernel
