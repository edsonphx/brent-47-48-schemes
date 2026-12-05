import Brent.Paper2.RestrictedTangents.External.QuarterKernelTranspose

/-! Shared transpose binding, independent of the full Jacobian
product checks. Projection certificates need only this theorem. -/
namespace Brent.Paper2.RestrictedTangents.External.QuarterKernel
open Brent.PackedRank Brent.Paper2.RankWitness
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem transpose_checks : ∀ x, transposeCheck x = true := by
  apply all_of_blocks _ 36 (by decide)
  intro b
  fin_cases b
  · exact transpose_block_0
  · exact transpose_block_1
  · exact transpose_block_2
  · exact transpose_block_3
  · exact transpose_block_4
  · exact transpose_block_5
  · exact transpose_block_6
  · exact transpose_block_7
  · exact transpose_block_8
  · exact transpose_block_9
  · exact transpose_block_10
  · exact transpose_block_11
  · exact transpose_block_12
  · exact transpose_block_13
  · exact transpose_block_14
  · exact transpose_block_15
  · exact transpose_block_16
  · exact transpose_block_17
  · exact transpose_block_18
  · exact transpose_block_19
  · exact transpose_block_20
  · exact transpose_block_21
  · exact transpose_block_22
  · exact transpose_block_23
  · exact transpose_block_24
  · exact transpose_block_25
  · exact transpose_block_26
  · exact transpose_block_27
  · exact transpose_block_28
  · exact transpose_block_29
  · exact transpose_block_30
  · exact transpose_block_31
  · exact transpose_block_32
  · exact transpose_block_33
  · exact transpose_block_34
  · exact transpose_block_35

theorem transpose_binding (x : Fin 2304) :
    transposeRow QuarterBasis.vector x = coordinates x :=
  of_decide_eq_true (transpose_checks x)

end Brent.Paper2.RestrictedTangents.External.QuarterKernel
