import Brent.Paper2.RestrictedTangents.External.QuarterTransposeBinding
import Brent.Paper2.RestrictedTangents.External.QuarterKernelProduct0
import Brent.Paper2.RestrictedTangents.External.QuarterKernelProduct1
import Brent.Paper2.RestrictedTangents.External.QuarterKernelProduct2
import Brent.Paper2.RestrictedTangents.External.QuarterKernelProduct3

namespace Brent.Paper2.RestrictedTangents.External.QuarterKernel
open Brent.PackedRank Brent.Paper2.RankWitness
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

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

end Brent.Paper2.RestrictedTangents.External.QuarterKernel

#print axioms Brent.Paper2.RestrictedTangents.External.QuarterKernel.members
#print axioms Brent.Paper2.RestrictedTangents.External.QuarterKernel.independent
