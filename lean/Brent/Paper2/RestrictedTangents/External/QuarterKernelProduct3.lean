import Brent.Paper2.RestrictedTangents.External.QuarterKernelData

namespace Brent.Paper2.RestrictedTangents.External.QuarterKernel
open Brent.Paper2.RankWitness
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem product_block_48 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (3072+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_49 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (3136+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_50 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (3200+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_51 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (3264+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_52 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (3328+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_53 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (3392+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_54 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (3456+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_55 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (3520+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_56 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (3584+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_57 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (3648+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_58 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (3712+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_59 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (3776+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_60 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (3840+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_61 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (3904+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_62 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (3968+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_63 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (4032+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

end Brent.Paper2.RestrictedTangents.External.QuarterKernel
