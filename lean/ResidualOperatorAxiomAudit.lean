import Brent.Paper2.Residual.CertifiedInverse
import Brent.Paper2.Residual.OmissionClosure
import Brent.Paper2.Residual.LinearOperators
import Brent.Paper2.Residual.CoefficientMatrix
import Brent.Paper2.Residual.GroupBinding
import Lean.Util.CollectAxioms

/-! Transitive trust audit for certified matrix inverses and residual operators.

The inverse theorems retain their explicit determinant or inverse equations.
The coefficient bindings retain the physical equations as hypotheses; the
rank-84 closure theorem retains the supplied minor and coefficient bindings.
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
    ``Brent.Paper2.Residual.GroupBinding.moving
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
