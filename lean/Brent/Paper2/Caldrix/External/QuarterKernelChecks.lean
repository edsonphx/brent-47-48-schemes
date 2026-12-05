import Brent.Paper2.Caldrix.External.QuarterKernelTranspose
import Brent.Paper2.Caldrix.External.QuarterKernelProduct0
import Brent.Paper2.Caldrix.External.QuarterKernelProduct1
import Brent.Paper2.Caldrix.External.QuarterKernelProduct2
import Brent.Paper2.Caldrix.External.QuarterKernelProduct3

namespace Brent.Paper2.Caldrix.External.QuarterKernel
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

theorem product_checks : ∀ e, productCheck e = true := by
  apply all_of_blocks _ 64 (by decide)
  intro b
  fin_cases b
  · exact product_block_0
  · exact product_block_1
  · exact product_block_2
  · exact product_block_3
  · exact product_block_4
  · exact product_block_5
  · exact product_block_6
  · exact product_block_7
  · exact product_block_8
  · exact product_block_9
  · exact product_block_10
  · exact product_block_11
  · exact product_block_12
  · exact product_block_13
  · exact product_block_14
  · exact product_block_15
  · exact product_block_16
  · exact product_block_17
  · exact product_block_18
  · exact product_block_19
  · exact product_block_20
  · exact product_block_21
  · exact product_block_22
  · exact product_block_23
  · exact product_block_24
  · exact product_block_25
  · exact product_block_26
  · exact product_block_27
  · exact product_block_28
  · exact product_block_29
  · exact product_block_30
  · exact product_block_31
  · exact product_block_32
  · exact product_block_33
  · exact product_block_34
  · exact product_block_35
  · exact product_block_36
  · exact product_block_37
  · exact product_block_38
  · exact product_block_39
  · exact product_block_40
  · exact product_block_41
  · exact product_block_42
  · exact product_block_43
  · exact product_block_44
  · exact product_block_45
  · exact product_block_46
  · exact product_block_47
  · exact product_block_48
  · exact product_block_49
  · exact product_block_50
  · exact product_block_51
  · exact product_block_52
  · exact product_block_53
  · exact product_block_54
  · exact product_block_55
  · exact product_block_56
  · exact product_block_57
  · exact product_block_58
  · exact product_block_59
  · exact product_block_60
  · exact product_block_61
  · exact product_block_62
  · exact product_block_63

theorem transpose_binding (x : Fin 2304) :
    transposeRow QuarterBasis.vector x = coordinates x :=
  of_decide_eq_true (transpose_checks x)

theorem product_binding (e : E) :
    productRow source coordinates e = zero := by
  have h : decide (productRow source coordinates
      (equationNumber.symm (equationNumber e)) = zero) = true :=
    product_checks (equationNumber e)
  simpa only [Equiv.symm_apply_apply] using of_decide_eq_true h

theorem members (j : Fin 55) :
    basisVector QuarterBasis.vector j ∈ LinearMap.ker
      ((ambientJacobian source).map (Int.castRingHom F3)).mulVecLin :=
  basis_in_kernel source QuarterBasis.vector coordinates
    transpose_binding product_binding j

theorem independent : LinearIndependent F3 (basisVector QuarterBasis.vector) :=
  basis_independent QuarterBasis.vector QuarterBasis.free
    (by decide +kernel) (by decide +kernel)

end Brent.Paper2.Caldrix.External.QuarterKernel

#print axioms Brent.Paper2.Caldrix.External.QuarterKernel.members
#print axioms Brent.Paper2.Caldrix.External.QuarterKernel.independent
