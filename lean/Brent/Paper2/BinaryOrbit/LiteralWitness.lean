import Brent.Paper2.BinaryOrbit.LiteralWitness.AT47
import Brent.Paper2.BinaryOrbit.LiteralWitness.KM47
import Brent.Paper2.BinaryOrbit.LiteralWitness.C3
import Brent.Paper2.BinaryOrbit.LiteralWitness.C4
import Brent.Paper2.BinaryOrbit.LiteralWitness.C5
import Brent.Paper2.BinaryOrbit.LiteralWitness.Gamma47B
import Brent.Paper2.BinaryScheme.BinaryGeometry

namespace Brent.Paper2.BinaryOrbit
open scoped BigOperators

theorem literalColumns (p : BinaryPoint) (i : Fin 2256) :
    literalColumn p i = 0 := by
  cases p
  · exact literalColumns_at47 i
  · exact literalColumns_km47 i
  · exact literalColumns_c3 i
  · exact literalColumns_c4 i
  · exact literalColumns_c5 i
  · exact literalColumns_gamma47B i

theorem literalResidual (p : BinaryPoint) :
    (∑ b : Fin 64, residualBlock p b) = 1 := by
  cases p
  · exact literalResidual_at47
  · exact literalResidual_km47
  · exact literalResidual_c3
  · exact literalResidual_c4
  · exact literalResidual_c5
  · exact literalResidual_gamma47B

/-- The actual Appendix functional, not just an existential separator. -/
theorem literalWitness_jacobian (p : BinaryPoint) (x : Variable Vertex Term47) :
    literalFunctional p (fun e => (binary p).jacobianColumn x e.1 e.2.1 e.2.2) = 0 := by
  have h : SparseRow.decode (K := ZMod 2)
      (fun e : EquationIndex Vertex => (equationNumber e).val)
      (binaryOriginal p (variableNumber 47 x)) =
      (fun e => (binary p).jacobianColumn x e.1 e.2.1 e.2.2) := by
    funext e
    simp only [binaryOriginal,Equiv.symm_apply_apply,SparseRow.decode,
      sparseJacobianColumn_correct,binary,jacobianColumn_cast]
  rw [← h,literalFunctional_decode]
  exact literalColumns p (variableNumber 47 x)

theorem literalWitness_halfResidual (p : BinaryPoint) :
    literalFunctional p (obstruction p) = 1 := by
  change literalFunctional p (fun e => (halfResidual p e : ZMod 2)) = 1
  rw [literalFunctional_residual,literalResidual]

theorem literalWitness (p : BinaryPoint) :
    (∀ x : Variable Vertex Term47,
      literalFunctional p (fun e => (binary p).jacobianColumn x e.1 e.2.1 e.2.2) = 0) ∧
      literalFunctional p (obstruction p) = 1 :=
  ⟨literalWitness_jacobian p,literalWitness_halfResidual p⟩

end Brent.Paper2.BinaryOrbit
