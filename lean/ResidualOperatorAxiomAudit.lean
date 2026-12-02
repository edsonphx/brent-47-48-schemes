import Brent.Paper2.Residual.CertifiedInverse
import Brent.Paper2.Residual.OmissionClosure
import Brent.Paper2.Residual.LinearOperators
import Brent.Paper2.Residual.CoefficientMatrix
import Brent.Paper2.Residual.GroupBinding
import Brent.Paper2.Residual.ActualAnchorData
import Brent.Paper2.Residual.ActualAnchorGroups
import Brent.Paper2.Residual.ActualAnchorCoefficient
import Brent.Paper2.Residual.ActualAnchorPhysical
import Brent.Paper2.Residual.ActualAnchorRank84
import Brent.Paper2.Residual.ActualAnchorVertical
import Brent.Paper2.Residual.QuadricAnchor
import Brent.Paper2.Residual.GraphAnchor
import Lean.Util.CollectAxioms

/-! Transitive trust audit for certified matrix inverses, residual operators,
and modular anchor certificates.

The inverse theorems retain their explicit determinant or inverse equations.
The coefficient bindings retain the physical equations as hypotheses; the
rank-84 closure theorem retains the supplied minor and coefficient bindings.
The modular anchor checks retain the fixed field ZMod 3943; binding to the
rational source and generic compatibility remain separate obligations.
-/

#check @Brent.Paper2.Residual.InverseReplay.certified_left
#check @Brent.Paper2.Residual.InverseReplay.certified_right
#check @Brent.Paper2.Residual.InverseReplay.certified_eq_nonsing
#check @Brent.Paper2.Residual.InverseReplay.map_certified
#check @Brent.Paper2.Residual.OmissionClosure.close_from_integer_minor
#check @Brent.Paper2.Residual.LinearOperators.first_apply
#check @Brent.Paper2.Residual.CoefficientMatrix.matrix_apply
#check @Brent.Paper2.Residual.GroupBinding.ordinary
#check @Brent.Paper2.Residual.GroupBinding.moving

#check @Brent.Paper2.Residual.ActualAnchor.partition
#check @Brent.Paper2.Residual.ActualAnchor.cache_eq
#check @Brent.Paper2.Residual.ActualAnchor.inverse_eq
#check @Brent.Paper2.Residual.ActualAnchor.reference_inverses

#check @Brent.Paper2.Residual.ActualAnchor.slice_binding
#check @Brent.Paper2.Residual.ActualAnchor.physical_inverse_entries
#check @Brent.Paper2.Residual.ActualAnchor.physical_minor_ne_zero
#check @Brent.Paper2.Residual.ActualAnchor.schur_minor
#check @Brent.Paper2.Residual.ActualAnchor.normal_derivative
#check @Brent.Paper2.Residual.ActualAnchor.augmented_inverse_entries
#check @Brent.Paper2.Residual.ActualAnchor.augmented_minor_ne_zero
#check @Brent.Paper2.Residual.ActualAnchor.spectral_pivot_inverse
#check @Brent.Paper2.Residual.ActualAnchor.residual_inverse_entries
#check @Brent.Paper2.Residual.ActualAnchor.residual_minor_ne_zero
#check @Brent.Paper2.Residual.ActualAnchor.rank84
#check @Brent.Paper2.Residual.ActualAnchor.vertical_minor_mod
#check @Brent.Paper2.Residual.ActualAnchor.cubic_b_partial_mod
#check @Brent.Paper2.Residual.ActualAnchor.base_moduli_minor
#check @Brent.Paper2.Residual.ActualAnchor.base_moduli_residue
#check @Brent.Paper2.Residual.ActualAnchor.joint_minor_mod
#check @Brent.Paper2.Residual.ActualAnchor.quad_checks
#check @Brent.Paper2.Residual.ActualAnchor.quad_inverse
#check @Brent.Paper2.Residual.ActualAnchor.quad_minor_ne_zero
#check @Brent.Paper2.Residual.ActualAnchor.quad_units
#check @Brent.Paper2.Residual.ActualAnchor.invariant_graph_checks
#check @Brent.Paper2.Residual.ActualAnchor.graph_trace_checks
#check @Brent.Paper2.Residual.ActualAnchor.target_minor_values
#check @Brent.Paper2.Residual.ActualAnchor.target_minor_nonzero
#check @Brent.Paper2.Residual.ActualAnchor.target_word_checks

open Lean in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let declarations : List Name := [
    ``Brent.Paper2.Residual.InverseReplay.M,
    ``Brent.Paper2.Residual.InverseReplay.cachedInverse,
    ``Brent.Paper2.Residual.InverseReplay.cachedInverse_eq,
    ``Brent.Paper2.Residual.InverseReplay.adjInverse,
    ``Brent.Paper2.Residual.InverseReplay.adjInverse_left,
    ``Brent.Paper2.Residual.InverseReplay.adjInverse_right,
    ``Brent.Paper2.Residual.InverseReplay.certified,
    ``Brent.Paper2.Residual.InverseReplay.certified_left,
    ``Brent.Paper2.Residual.InverseReplay.certified_right,
    ``Brent.Paper2.Residual.InverseReplay.certified_eq_nonsing,
    ``Brent.Paper2.Residual.InverseReplay.certified_of_left,
    ``Brent.Paper2.Residual.InverseReplay.certified_of_right,
    ``Brent.Paper2.Residual.InverseReplay.map_certified,
    ``Brent.Paper2.Residual.OmissionClosure.Groups,
    ``Brent.Paper2.Residual.OmissionClosure.Equations,
    ``Brent.Paper2.Residual.OmissionClosure.Pivots,
    ``Brent.Paper2.Residual.OmissionClosure.Omissions,
    ``Brent.Paper2.Residual.OmissionClosure.Rows,
    ``Brent.Paper2.Residual.OmissionClosure.close_from_integer_minor,
    ``Brent.Paper2.Residual.LinearOperators.left,
    ``Brent.Paper2.Residual.LinearOperators.right,
    ``Brent.Paper2.Residual.LinearOperators.normalization,
    ``Brent.Paper2.Residual.LinearOperators.comm,
    ``Brent.Paper2.Residual.LinearOperators.comm_apply,
    ``Brent.Paper2.Residual.LinearOperators.transfer,
    ``Brent.Paper2.Residual.LinearOperators.transfer_apply,
    ``Brent.Paper2.Residual.LinearOperators.first,
    ``Brent.Paper2.Residual.LinearOperators.first_apply,
    ``Brent.Paper2.Residual.CoefficientMatrix.ResidualMap,
    ``Brent.Paper2.Residual.CoefficientMatrix.ordinaryFirst,
    ``Brent.Paper2.Residual.CoefficientMatrix.ordinarySecond,
    ``Brent.Paper2.Residual.CoefficientMatrix.movingSecond,
    ``Brent.Paper2.Residual.CoefficientMatrix.selected,
    ``Brent.Paper2.Residual.CoefficientMatrix.matrix,
    ``Brent.Paper2.Residual.CoefficientMatrix.matrix_entry,
    ``Brent.Paper2.Residual.CoefficientMatrix.matrix_apply,
    ``Brent.Paper2.Residual.GroupBinding.entries,
    ``Brent.Paper2.Residual.GroupBinding.ordinary,
    ``Brent.Paper2.Residual.GroupBinding.moving,
    ``Brent.Paper2.Residual.ActualAnchor.F,
    ``Brent.Paper2.Residual.ActualAnchor.I,
    ``Brent.Paper2.Residual.ActualAnchor.M,
    ``Brent.Paper2.Residual.ActualAnchor.Slices,
    ``Brent.Paper2.Residual.ActualAnchor.parity,
    ``Brent.Paper2.Residual.ActualAnchor.packedIndex,
    ``Brent.Paper2.Residual.ActualAnchor.unpack,
    ``Brent.Paper2.Residual.ActualAnchor.packedT,
    ``Brent.Paper2.Residual.ActualAnchor.packedVelocity,
    ``Brent.Paper2.Residual.ActualAnchor.packedW,
    ``Brent.Paper2.Residual.ActualAnchor.T,
    ``Brent.Paper2.Residual.ActualAnchor.velocity,
    ``Brent.Paper2.Residual.ActualAnchor.W,
    ``Brent.Paper2.Residual.ActualAnchor.omitted,
    ``Brent.Paper2.Residual.ActualAnchor.selected,
    ``Brent.Paper2.Residual.ActualAnchor.partition,
    ``Brent.Paper2.Residual.ActualAnchor.spectralRows,
    ``Brent.Paper2.Residual.ActualAnchor.spectralCols,
    ``Brent.Paper2.Residual.ActualAnchor.minorRows,
    ``Brent.Paper2.Residual.ActualAnchor.cache,
    ``Brent.Paper2.Residual.ActualAnchor.cache_eq,
    ``Brent.Paper2.Residual.ActualAnchor.inverse,
    ``Brent.Paper2.Residual.ActualAnchor.inverse_eq,
    ``Brent.Paper2.Residual.ActualAnchor.mode,
    ``Brent.Paper2.Residual.ActualAnchor.moving,
    ``Brent.Paper2.Residual.ActualAnchor.permute,
    ``Brent.Paper2.Residual.ActualAnchor.combine,
    ``Brent.Paper2.Residual.ActualAnchor.tt,
    ``Brent.Paper2.Residual.ActualAnchor.normalReceiver,
    ``Brent.Paper2.Residual.ActualAnchor.regularReceiver,
    ``Brent.Paper2.Residual.ActualAnchor.Group,
    ``Brent.Paper2.Residual.ActualAnchor.group,
    ``Brent.Paper2.Residual.ActualAnchor.reference_inverses,
    ``Brent.Paper2.Residual.ActualAnchor.error,
    ``Brent.Paper2.Residual.ActualAnchor.commDiff,
    ``Brent.Paper2.Residual.ActualAnchor.entry,
    ``Brent.Paper2.Residual.ActualAnchor.Hcol,
    ``Brent.Paper2.Residual.ActualAnchor.J,
    ``Brent.Paper2.Residual.ActualAnchor.H,
    ``Brent.Paper2.Residual.ActualAnchor.pivot,
    ``Brent.Paper2.Residual.ActualAnchor.Qgroup,
    ``Brent.Paper2.Residual.ActualAnchor.Q,
    ``Brent.Paper2.Residual.ActualAnchor.residualMinor,
    ``Brent.Paper2.Residual.ActualAnchor.coefficient,
    ``Brent.Paper2.Residual.ActualAnchor.ref,
    ``Brent.Paper2.Residual.ActualAnchor.gen,
    ``Brent.Paper2.Residual.ActualAnchor.powerBasis,
    ``Brent.Paper2.Residual.ActualAnchor.sliceFromBasis,
    ``Brent.Paper2.Residual.ActualAnchor.slice_binding,
    ``Brent.Paper2.Residual.ActualAnchor.retained,
    ``Brent.Paper2.Residual.ActualAnchor.basisDerivative,
    ``Brent.Paper2.Residual.ActualAnchor.direction,
    ``Brent.Paper2.Residual.ActualAnchor.physicalJac,
    ``Brent.Paper2.Residual.ActualAnchor.physicalCols,
    ``Brent.Paper2.Residual.ActualAnchor.physicalMinor,
    ``Brent.Paper2.Residual.ActualAnchor.physical_inverse_entries,
    ``Brent.Paper2.Residual.ActualAnchor.physical_minor_ne_zero,
    ``Brent.Paper2.Residual.ActualAnchor.schurRows,
    ``Brent.Paper2.Residual.ActualAnchor.schurCols,
    ``Brent.Paper2.Residual.ActualAnchor.flatten,
    ``Brent.Paper2.Residual.ActualAnchor.schurPivot,
    ``Brent.Paper2.Residual.ActualAnchor.schurDerivative,
    ``Brent.Paper2.Residual.ActualAnchor.schur_minor,
    ``Brent.Paper2.Residual.ActualAnchor.normal_derivative,
    ``Brent.Paper2.Residual.ActualAnchor.augmentedPhysical,
    ``Brent.Paper2.Residual.ActualAnchor.augmentedMinor,
    ``Brent.Paper2.Residual.ActualAnchor.augmented_inverse_entries,
    ``Brent.Paper2.Residual.ActualAnchor.augmented_minor_ne_zero,
    ``Brent.Paper2.Residual.ActualAnchor.spectral_pivot_inverse,
    ``Brent.Paper2.Residual.ActualAnchor.residualInverse,
    ``Brent.Paper2.Residual.ActualAnchor.residual_inverse_entries,
    ``Brent.Paper2.Residual.ActualAnchor.residual_minor_ne_zero,
    ``Brent.Paper2.Residual.ActualAnchor.rank84,
    ``Brent.Paper2.Residual.ActualAnchor.verticalRows,
    ``Brent.Paper2.Residual.ActualAnchor.verticalMinorF,
    ``Brent.Paper2.Residual.ActualAnchor.vertical_minor_mod,
    ``Brent.Paper2.Residual.ActualAnchor.cubic_b_partial_mod,
    ``Brent.Paper2.Residual.ActualAnchor.baseModuliMinorQ,
    ``Brent.Paper2.Residual.ActualAnchor.base_moduli_minor,
    ``Brent.Paper2.Residual.ActualAnchor.base_moduli_residue,
    ``Brent.Paper2.Residual.ActualAnchor.joint_minor_mod,
    ``Brent.Paper2.Residual.ActualAnchor.quadIndex,
    ``Brent.Paper2.Residual.ActualAnchor.quadWords,
    ``Brent.Paper2.Residual.ActualAnchor.transferWords,
    ``Brent.Paper2.Residual.ActualAnchor.quadMatrix,
    ``Brent.Paper2.Residual.ActualAnchor.quadRhs,
    ``Brent.Paper2.Residual.ActualAnchor.quadRows,
    ``Brent.Paper2.Residual.ActualAnchor.quadCoeff,
    ``Brent.Paper2.Residual.ActualAnchor.quadMinor,
    ``Brent.Paper2.Residual.ActualAnchor.quad_checks,
    ``Brent.Paper2.Residual.ActualAnchor.quad_inverse,
    ``Brent.Paper2.Residual.ActualAnchor.quad_minor_ne_zero,
    ``Brent.Paper2.Residual.ActualAnchor.eta,
    ``Brent.Paper2.Residual.ActualAnchor.delta,
    ``Brent.Paper2.Residual.ActualAnchor.kappa,
    ``Brent.Paper2.Residual.ActualAnchor.chi,
    ``Brent.Paper2.Residual.ActualAnchor.quad_units,
    ``Brent.Paper2.Residual.ActualAnchor.PairM,
    ``Brent.Paper2.Residual.ActualAnchor.plus,
    ``Brent.Paper2.Residual.ActualAnchor.minus,
    ``Brent.Paper2.Residual.ActualAnchor.scale,
    ``Brent.Paper2.Residual.ActualAnchor.times,
    ``Brent.Paper2.Residual.ActualAnchor.liftM,
    ``Brent.Paper2.Residual.ActualAnchor.zeroPair,
    ``Brent.Paper2.Residual.ActualAnchor.tracePair,
    ``Brent.Paper2.Residual.ActualAnchor.grading,
    ``Brent.Paper2.Residual.ActualAnchor.graphT,
    ``Brent.Paper2.Residual.ActualAnchor.graphUm,
    ``Brent.Paper2.Residual.ActualAnchor.graphUp,
    ``Brent.Paper2.Residual.ActualAnchor.graphFirst,
    ``Brent.Paper2.Residual.ActualAnchor.graphSecond,
    ``Brent.Paper2.Residual.ActualAnchor.restrictS,
    ``Brent.Paper2.Residual.ActualAnchor.restrictJ,
    ``Brent.Paper2.Residual.ActualAnchor.invariant_graph_checks,
    ``Brent.Paper2.Residual.ActualAnchor.graph_trace_checks,
    ``Brent.Paper2.Residual.ActualAnchor.targetMinor,
    ``Brent.Paper2.Residual.ActualAnchor.target_minor_values,
    ``Brent.Paper2.Residual.ActualAnchor.target_minor_nonzero,
    ``Brent.Paper2.Residual.ActualAnchor.targetCoefficient,
    ``Brent.Paper2.Residual.ActualAnchor.target_word_checks
  ]
  let mut state : Lean.CollectAxioms.State := {}
  for declaration in declarations do
    let (_, nextState) := ((Lean.CollectAxioms.collect declaration).run env).run state
    state := nextState
    for dependency in state.axioms do
      unless allowed.contains dependency do
        throwError "Unexpected axiom {dependency} in {declaration}"
  logInfo m!"Residual operator audit passed for {declarations.length} declarations."

-- Brent.Paper2.Residual.CertifiedInverse
#print axioms Brent.Paper2.Residual.InverseReplay.M
#print axioms Brent.Paper2.Residual.InverseReplay.cachedInverse
#print axioms Brent.Paper2.Residual.InverseReplay.cachedInverse_eq
#print axioms Brent.Paper2.Residual.InverseReplay.adjInverse
#print axioms Brent.Paper2.Residual.InverseReplay.adjInverse_left
#print axioms Brent.Paper2.Residual.InverseReplay.adjInverse_right
#print axioms Brent.Paper2.Residual.InverseReplay.certified
#print axioms Brent.Paper2.Residual.InverseReplay.certified_left
#print axioms Brent.Paper2.Residual.InverseReplay.certified_right
#print axioms Brent.Paper2.Residual.InverseReplay.certified_eq_nonsing
#print axioms Brent.Paper2.Residual.InverseReplay.certified_of_left
#print axioms Brent.Paper2.Residual.InverseReplay.certified_of_right
#print axioms Brent.Paper2.Residual.InverseReplay.map_certified

-- Brent.Paper2.Residual.OmissionClosure
#print axioms Brent.Paper2.Residual.OmissionClosure.Groups
#print axioms Brent.Paper2.Residual.OmissionClosure.Equations
#print axioms Brent.Paper2.Residual.OmissionClosure.Pivots
#print axioms Brent.Paper2.Residual.OmissionClosure.Omissions
#print axioms Brent.Paper2.Residual.OmissionClosure.Rows
#print axioms Brent.Paper2.Residual.OmissionClosure.close_from_integer_minor

-- Brent.Paper2.Residual.LinearOperators
#print axioms Brent.Paper2.Residual.LinearOperators.left
#print axioms Brent.Paper2.Residual.LinearOperators.right
#print axioms Brent.Paper2.Residual.LinearOperators.normalization
#print axioms Brent.Paper2.Residual.LinearOperators.comm
#print axioms Brent.Paper2.Residual.LinearOperators.comm_apply
#print axioms Brent.Paper2.Residual.LinearOperators.transfer
#print axioms Brent.Paper2.Residual.LinearOperators.transfer_apply
#print axioms Brent.Paper2.Residual.LinearOperators.first
#print axioms Brent.Paper2.Residual.LinearOperators.first_apply

-- Brent.Paper2.Residual.CoefficientMatrix
#print axioms Brent.Paper2.Residual.CoefficientMatrix.ResidualMap
#print axioms Brent.Paper2.Residual.CoefficientMatrix.ordinaryFirst
#print axioms Brent.Paper2.Residual.CoefficientMatrix.ordinarySecond
#print axioms Brent.Paper2.Residual.CoefficientMatrix.movingSecond
#print axioms Brent.Paper2.Residual.CoefficientMatrix.selected
#print axioms Brent.Paper2.Residual.CoefficientMatrix.matrix
#print axioms Brent.Paper2.Residual.CoefficientMatrix.matrix_entry
#print axioms Brent.Paper2.Residual.CoefficientMatrix.matrix_apply

-- Brent.Paper2.Residual.GroupBinding
#print axioms Brent.Paper2.Residual.GroupBinding.entries
#print axioms Brent.Paper2.Residual.GroupBinding.ordinary
#print axioms Brent.Paper2.Residual.GroupBinding.moving

-- Brent.Paper2.Residual.ActualAnchorData
#print axioms Brent.Paper2.Residual.ActualAnchor.F
#print axioms Brent.Paper2.Residual.ActualAnchor.I
#print axioms Brent.Paper2.Residual.ActualAnchor.M
#print axioms Brent.Paper2.Residual.ActualAnchor.Slices
#print axioms Brent.Paper2.Residual.ActualAnchor.parity
#print axioms Brent.Paper2.Residual.ActualAnchor.packedIndex
#print axioms Brent.Paper2.Residual.ActualAnchor.unpack
#print axioms Brent.Paper2.Residual.ActualAnchor.packedT
#print axioms Brent.Paper2.Residual.ActualAnchor.packedVelocity
#print axioms Brent.Paper2.Residual.ActualAnchor.packedW
#print axioms Brent.Paper2.Residual.ActualAnchor.T
#print axioms Brent.Paper2.Residual.ActualAnchor.velocity
#print axioms Brent.Paper2.Residual.ActualAnchor.W
#print axioms Brent.Paper2.Residual.ActualAnchor.omitted
#print axioms Brent.Paper2.Residual.ActualAnchor.selected
#print axioms Brent.Paper2.Residual.ActualAnchor.partition
#print axioms Brent.Paper2.Residual.ActualAnchor.spectralRows
#print axioms Brent.Paper2.Residual.ActualAnchor.spectralCols
#print axioms Brent.Paper2.Residual.ActualAnchor.minorRows

-- Brent.Paper2.Residual.ActualAnchorGroups
#print axioms Brent.Paper2.Residual.ActualAnchor.cache
#print axioms Brent.Paper2.Residual.ActualAnchor.cache_eq
#print axioms Brent.Paper2.Residual.ActualAnchor.inverse
#print axioms Brent.Paper2.Residual.ActualAnchor.inverse_eq
#print axioms Brent.Paper2.Residual.ActualAnchor.mode
#print axioms Brent.Paper2.Residual.ActualAnchor.moving
#print axioms Brent.Paper2.Residual.ActualAnchor.permute
#print axioms Brent.Paper2.Residual.ActualAnchor.combine
#print axioms Brent.Paper2.Residual.ActualAnchor.tt
#print axioms Brent.Paper2.Residual.ActualAnchor.normalReceiver
#print axioms Brent.Paper2.Residual.ActualAnchor.regularReceiver
#print axioms Brent.Paper2.Residual.ActualAnchor.Group
#print axioms Brent.Paper2.Residual.ActualAnchor.group
#print axioms Brent.Paper2.Residual.ActualAnchor.reference_inverses

-- Brent.Paper2.Residual.ActualAnchorCoefficient
#print axioms Brent.Paper2.Residual.ActualAnchor.error
#print axioms Brent.Paper2.Residual.ActualAnchor.commDiff
#print axioms Brent.Paper2.Residual.ActualAnchor.entry
#print axioms Brent.Paper2.Residual.ActualAnchor.Hcol
#print axioms Brent.Paper2.Residual.ActualAnchor.J
#print axioms Brent.Paper2.Residual.ActualAnchor.H
#print axioms Brent.Paper2.Residual.ActualAnchor.pivot
#print axioms Brent.Paper2.Residual.ActualAnchor.Qgroup
#print axioms Brent.Paper2.Residual.ActualAnchor.Q
#print axioms Brent.Paper2.Residual.ActualAnchor.residualMinor

-- Brent.Paper2.Residual.ActualAnchorPhysical
#print axioms Brent.Paper2.Residual.ActualAnchor.coefficient
#print axioms Brent.Paper2.Residual.ActualAnchor.ref
#print axioms Brent.Paper2.Residual.ActualAnchor.gen
#print axioms Brent.Paper2.Residual.ActualAnchor.powerBasis
#print axioms Brent.Paper2.Residual.ActualAnchor.sliceFromBasis
#print axioms Brent.Paper2.Residual.ActualAnchor.slice_binding
#print axioms Brent.Paper2.Residual.ActualAnchor.retained
#print axioms Brent.Paper2.Residual.ActualAnchor.basisDerivative
#print axioms Brent.Paper2.Residual.ActualAnchor.direction
#print axioms Brent.Paper2.Residual.ActualAnchor.physicalJac
#print axioms Brent.Paper2.Residual.ActualAnchor.physicalCols
#print axioms Brent.Paper2.Residual.ActualAnchor.physicalMinor
#print axioms Brent.Paper2.Residual.ActualAnchor.physical_inverse_entries
#print axioms Brent.Paper2.Residual.ActualAnchor.physical_minor_ne_zero
#print axioms Brent.Paper2.Residual.ActualAnchor.schurRows
#print axioms Brent.Paper2.Residual.ActualAnchor.schurCols
#print axioms Brent.Paper2.Residual.ActualAnchor.flatten
#print axioms Brent.Paper2.Residual.ActualAnchor.schurPivot
#print axioms Brent.Paper2.Residual.ActualAnchor.schurDerivative
#print axioms Brent.Paper2.Residual.ActualAnchor.schur_minor
#print axioms Brent.Paper2.Residual.ActualAnchor.normal_derivative
#print axioms Brent.Paper2.Residual.ActualAnchor.augmentedPhysical
#print axioms Brent.Paper2.Residual.ActualAnchor.augmentedMinor
#print axioms Brent.Paper2.Residual.ActualAnchor.augmented_inverse_entries
#print axioms Brent.Paper2.Residual.ActualAnchor.augmented_minor_ne_zero

-- Brent.Paper2.Residual.ActualAnchorRank84
#print axioms Brent.Paper2.Residual.ActualAnchor.spectral_pivot_inverse
#print axioms Brent.Paper2.Residual.ActualAnchor.residualInverse
#print axioms Brent.Paper2.Residual.ActualAnchor.residual_inverse_entries
#print axioms Brent.Paper2.Residual.ActualAnchor.residual_minor_ne_zero
#print axioms Brent.Paper2.Residual.ActualAnchor.rank84

-- Brent.Paper2.Residual.ActualAnchorVertical
#print axioms Brent.Paper2.Residual.ActualAnchor.verticalRows
#print axioms Brent.Paper2.Residual.ActualAnchor.verticalMinorF
#print axioms Brent.Paper2.Residual.ActualAnchor.vertical_minor_mod
#print axioms Brent.Paper2.Residual.ActualAnchor.cubic_b_partial_mod
#print axioms Brent.Paper2.Residual.ActualAnchor.baseModuliMinorQ
#print axioms Brent.Paper2.Residual.ActualAnchor.base_moduli_minor
#print axioms Brent.Paper2.Residual.ActualAnchor.base_moduli_residue
#print axioms Brent.Paper2.Residual.ActualAnchor.joint_minor_mod

-- Brent.Paper2.Residual.QuadricAnchor
#print axioms Brent.Paper2.Residual.ActualAnchor.quadIndex
#print axioms Brent.Paper2.Residual.ActualAnchor.quadWords
#print axioms Brent.Paper2.Residual.ActualAnchor.transferWords
#print axioms Brent.Paper2.Residual.ActualAnchor.quadMatrix
#print axioms Brent.Paper2.Residual.ActualAnchor.quadRhs
#print axioms Brent.Paper2.Residual.ActualAnchor.quadRows
#print axioms Brent.Paper2.Residual.ActualAnchor.quadCoeff
#print axioms Brent.Paper2.Residual.ActualAnchor.quadMinor
#print axioms Brent.Paper2.Residual.ActualAnchor.quad_checks
#print axioms Brent.Paper2.Residual.ActualAnchor.quad_inverse
#print axioms Brent.Paper2.Residual.ActualAnchor.quad_minor_ne_zero
#print axioms Brent.Paper2.Residual.ActualAnchor.eta
#print axioms Brent.Paper2.Residual.ActualAnchor.delta
#print axioms Brent.Paper2.Residual.ActualAnchor.kappa
#print axioms Brent.Paper2.Residual.ActualAnchor.chi
#print axioms Brent.Paper2.Residual.ActualAnchor.quad_units

-- Brent.Paper2.Residual.GraphAnchor
#print axioms Brent.Paper2.Residual.ActualAnchor.PairM
#print axioms Brent.Paper2.Residual.ActualAnchor.plus
#print axioms Brent.Paper2.Residual.ActualAnchor.minus
#print axioms Brent.Paper2.Residual.ActualAnchor.scale
#print axioms Brent.Paper2.Residual.ActualAnchor.times
#print axioms Brent.Paper2.Residual.ActualAnchor.liftM
#print axioms Brent.Paper2.Residual.ActualAnchor.zeroPair
#print axioms Brent.Paper2.Residual.ActualAnchor.tracePair
#print axioms Brent.Paper2.Residual.ActualAnchor.grading
#print axioms Brent.Paper2.Residual.ActualAnchor.graphT
#print axioms Brent.Paper2.Residual.ActualAnchor.graphUm
#print axioms Brent.Paper2.Residual.ActualAnchor.graphUp
#print axioms Brent.Paper2.Residual.ActualAnchor.graphFirst
#print axioms Brent.Paper2.Residual.ActualAnchor.graphSecond
#print axioms Brent.Paper2.Residual.ActualAnchor.restrictS
#print axioms Brent.Paper2.Residual.ActualAnchor.restrictJ
#print axioms Brent.Paper2.Residual.ActualAnchor.invariant_graph_checks
#print axioms Brent.Paper2.Residual.ActualAnchor.graph_trace_checks
#print axioms Brent.Paper2.Residual.ActualAnchor.targetMinor
#print axioms Brent.Paper2.Residual.ActualAnchor.target_minor_values
#print axioms Brent.Paper2.Residual.ActualAnchor.target_minor_nonzero
#print axioms Brent.Paper2.Residual.ActualAnchor.targetCoefficient
#print axioms Brent.Paper2.Residual.ActualAnchor.target_word_checks
