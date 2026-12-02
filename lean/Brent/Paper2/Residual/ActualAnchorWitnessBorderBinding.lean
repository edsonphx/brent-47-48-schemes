import Brent.Paper2.Residual.ActualAnchorWitnessMatrices
import Brent.Paper2.Residual.ActualAnchorNaturalWitnessSchur
import Brent.Paper2.Residual.ActualAnchorPhysicalWitnessPacked

/-! Bind the unchanged original literal matrices to the verified natural and
packed border certificates. No physical Jacobian binding or determinant is
used in these proofs. -/
namespace Brent.Paper2.Residual.ActualAnchor

/-- The original literal inverse is the original packed inverse witness. -/
theorem left_inverse_eq_packed :
    leftInverse = PhysicalMinorCertificate.leftInverseWitness := by
  apply Matrix.ext
  intro i j
  change (((PhysicalWitness.leftRows.getD i.val #[]).getD j.val 0 : Nat) : F) =
    (PhysicalMinorCertificate.naturalEntry PhysicalMinorCertificate.inverseRows
      i.val j.val : F)
  have h := PhysicalWitness.left_inverse_entries_eq_packed i j
  have hrows : PhysicalMinorCertificate.NaturalProduct.inverseRows =
      PhysicalMinorCertificate.inverseRows := rfl
  rw [hrows] at h
  exact congrArg (fun n : Nat => (n : F)) h

set_option maxRecDepth 1000000 in
/-- The original supplied inverse sends the original last column to the supplied solution. -/
theorem inverse_border_binding :
    leftInverse * lit.submatrix Fin.castSucc (fun _ : Fin 1 => Fin.last 172) =
      borderSolution := by
  rw [left_inverse_eq_packed]
  exact PhysicalMinorCertificate.packed_border_solution

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem schur_scalar_value : lit (Fin.last 172) (Fin.last 172) -
    (lit.submatrix (fun _ : Fin 1 => Fin.last 172) Fin.castSucc * borderSolution) 0 0 = 2052 := by
  simpa only [lit, borderSolution, Matrix.submatrix_apply, Matrix.mul_apply,
    Fin.val_last] using PhysicalMinorCertificate.border_schur_value

end Brent.Paper2.Residual.ActualAnchor
