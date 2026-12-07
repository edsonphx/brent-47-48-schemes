import Brent.Paper2.RestrictedTangents.External.QuarterKernelData

namespace Brent.Paper2.RestrictedTangents.External.QuarterKernel
open Brent.Paper2.RankWitness
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem product_block_32 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (2048+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_33 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (2112+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_34 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (2176+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_35 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (2240+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_36 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (2304+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_37 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (2368+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_38 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (2432+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_39 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (2496+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_40 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (2560+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_41 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (2624+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_42 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (2688+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_43 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (2752+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_44 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (2816+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_45 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (2880+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_46 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (2944+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

theorem product_block_47 : ∀ j : Fin 64,
    productCheck (Fin.ofNat 4096 (3008+j.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro b
  fin_cases b <;> decide +kernel

end Brent.Paper2.RestrictedTangents.External.QuarterKernel
