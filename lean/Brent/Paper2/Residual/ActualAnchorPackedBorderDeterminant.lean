import Brent.Paper2.Residual.ActualAnchorPackedMinorCertificate
import Brent.Paper2.Residual.ActualAnchorNaturalWitnessSchur
import Brent.LinearAlgebra.BorderedMatrixNonzero

/-!
# Determinants of the original packed witness border

The complete packed product certificate supplies the left inverse. The
unchanged original witness row, column and corner supply the scalar border.
These conclusions concern the packed block matrix; its binding to the original
Jacobian and reindexing of the augmented minor remain separate obligations.
-/

namespace Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate

theorem packed_minor_det_ne_zero : minorTable.det ≠ 0 := by
  have hdet : leftInverseWitness.det * minorTable.det = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_one] using congrArg Matrix.det witness_product
  intro hzero
  rw [hzero, mul_zero] at hdet
  have h01 : (0 : ZMod 3943) ≠ 1 := by decide +kernel
  exact h01 hdet

theorem packed_bordered_minor_det :
    (Matrix.fromBlocks minorTable
        (fun (i : Fin 172) (_ : Fin 1) =>
          (PhysicalWitness.minorCol172.getD i.val 0 : ZMod 3943))
        (fun (_ : Fin 1) (k : Fin 172) =>
          ((PhysicalWitness.minorCols.getD k.val #[]).getD 172 0 : ZMod 3943))
        (fun (_ : Fin 1) (_ : Fin 1) =>
          (PhysicalWitness.minorCol172.getD 172 0 : ZMod 3943))).det =
      minorTable.det * (2052 : ZMod 3943) := by
  have hdet := Brent.LinearAlgebra.BorderedMatrix.determinant_of_left_inverse
    minorTable leftInverseWitness
    (Matrix.of fun (i : Fin 172) (_ : Fin 1) =>
          (PhysicalWitness.minorCol172.getD i.val 0 : ZMod 3943))
    (Matrix.of fun (_ : Fin 1) (k : Fin 172) =>
          ((PhysicalWitness.minorCols.getD k.val #[]).getD 172 0 : ZMod 3943))
    (PhysicalWitness.minorCol172.getD 172 0 : ZMod 3943) witness_product
  rw [packed_border_schur_value] at hdet
  exact hdet

theorem packed_bordered_minor_det_ne_zero :
    (Matrix.fromBlocks minorTable
        (fun (i : Fin 172) (_ : Fin 1) =>
          (PhysicalWitness.minorCol172.getD i.val 0 : ZMod 3943))
        (fun (_ : Fin 1) (k : Fin 172) =>
          ((PhysicalWitness.minorCols.getD k.val #[]).getD 172 0 : ZMod 3943))
        (fun (_ : Fin 1) (_ : Fin 1) =>
          (PhysicalWitness.minorCol172.getD 172 0 : ZMod 3943))).det ≠ 0 := by
  exact Brent.LinearAlgebra.BorderedMatrix.determinant_ne_zero_of_schur_ne_zero
    minorTable leftInverseWitness
    (fun (i : Fin 172) (_ : Fin 1) =>
          (PhysicalWitness.minorCol172.getD i.val 0 : ZMod 3943))
    (fun (_ : Fin 1) (k : Fin 172) =>
          ((PhysicalWitness.minorCols.getD k.val #[]).getD 172 0 : ZMod 3943))
    (PhysicalWitness.minorCol172.getD 172 0 : ZMod 3943) witness_product
    packed_border_schur_ne_zero

end Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate
