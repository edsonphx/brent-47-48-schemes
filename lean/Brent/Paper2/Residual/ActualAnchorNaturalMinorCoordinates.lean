import Brent.Paper2.Residual.ActualAnchorNaturalMinorDataBinding
import Brent.Paper2.Residual.ActualAnchorJacobianData
import Mathlib.Data.Matrix.Basis

/-! Coordinate alignment of the natural minor model with the original Jacobian.
Only coordinates, derivative orders and cached indexing are identified here.
No copied power table or natural derivative entry is assumed to equal its
field-valued counterpart. -/

namespace Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalMinor

theorem row_eq (i : Fin 32) :
    row i = Brent.Paper2.Spectral.TransferJacobian.row i := by
  rfl

theorem col_eq (e : Nat) (i : Fin 32) :
    col e i = Brent.Paper2.Spectral.TransferJacobian.col e i := by
  rfl

theorem retained_eq : ∀ i : Fin 6, retained i = ActualAnchor.retained i := by
  decide +kernel

theorem derivative_order_val (k : Fin 8) (l : Fin 4) :
    (derivativeOrder k l).val = 2 * l.val + ActualAnchor.parity k := by
  change (2 * l.val + parity k) % 8 = 2 * l.val + parity k
  apply Nat.mod_eq_of_lt
  have hl := l.isLt
  have hp : parity k < 2 := Nat.mod_lt _ (by decide)
  omega

theorem elementary_eq_single (e : Nat) (i : Fin 32) :
    (Brent.Paper2.Spectral.TransferJacobian.elementary e i : M) =
      Matrix.single (row i) (col e i) (1 : F) := by
  ext a b
  simp only [Brent.Paper2.Spectral.TransferJacobian.elementary,
    Matrix.single_apply, row_eq, col_eq, eq_comm]

theorem physical_minor_direction (i j : Fin 172) :
    ActualAnchor.physicalMinor i j =
      ActualAnchor.direction (Fin.ofNat 2 (j.val / 88)) (Fin.ofNat 88 j.val)
        (Fin.ofNat 8 (selectedRow i / 32))
        (row (Fin.ofNat 32 (selectedRow i)))
        (col (parity (Fin.ofNat 8 (selectedRow i / 32)))
          (Fin.ofNat 32 (selectedRow i))) := by
  rw [ActualAnchor.physicalMinor, ActualAnchor.cache_eq]
  change ActualAnchor.physicalJac (ActualAnchor.selected i)
    (ActualAnchor.physicalCols j) = _
  rw [ActualAnchor.physicalJac_entry]
  simp only [ActualAnchor.physicalCols, ← selected_row_eq, ← row_eq, ← col_eq,
    ← parity_eq]

end Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalMinor
