import Brent.Paper2.RestrictedTangents.External.QuarterKernelData

namespace Brent.Paper2.RestrictedTangents.External.QuarterKernel
open Brent.Paper2.RankWitness
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem product_block_16 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (1024+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_17 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (1088+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_18 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (1152+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_19 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (1216+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_20 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (1280+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_21 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (1344+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_22 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (1408+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_23 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (1472+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_24 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (1536+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_25 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (1600+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_26 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (1664+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_27 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (1728+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_28 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (1792+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_29 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (1856+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_30 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (1920+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_31 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (1984+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

end Brent.Paper2.RestrictedTangents.External.QuarterKernel
