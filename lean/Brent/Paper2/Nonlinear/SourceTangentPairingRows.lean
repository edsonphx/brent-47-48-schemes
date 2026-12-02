import Brent.Paper2.Nonlinear.SourcePairingContractions
import Brent.Paper2.Nonlinear.SourceTangentAtZero

/-! The two original receiving rows with their frame denominator
already canceled by the physical alternating form. -/
namespace Brent.Paper2.Nonlinear.PhysicalSource
variable {K : Type*} [Field K] [CharZero K]

theorem omega_transpose (b : Base K) : (omega b).transpose= -omega b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [omega,Matrix.transpose_apply,Matrix.neg_apply] <;> ring

def pairedReceiver0 (b : Base K) : M4 (K:=K) :=
  pairedH1 b-omega b*diag (Eprime b 1)
def pairedReceiver1 (b : Base K) : M4 (K:=K) :=
  (-b.A⁻¹) • (pairedH0 b-omega b*diag (Eprime b 0))

theorem omega_receiver0 (b : Base K) (u : UnitOpen b) :
    omega b*receiver b 0=pairedReceiver0 b := by
  simp [receiver,pair,pairedReceiver0,Matrix.mul_sub,omega_H1 b u]

theorem omega_receiver1 (b : Base K) (u : UnitOpen b) :
    omega b*receiver b 1=pairedReceiver1 b := by
  simp [receiver,pair,pairedReceiver1,Matrix.mul_sub,Matrix.mul_smul,omega_H0 b u]

theorem omega_donor0 (b : Base K) (u : UnitOpen b) :
    omega b*donor b 0=pairedH0 b-omega b*diag (E b 0) := by
  rw [donor,Matrix.mul_sub,omega_H0 b u]

theorem omega_donor1 (b : Base K) (u : UnitOpen b) :
    omega b*donor b 1=pairedH1 b-omega b*diag (E b 1) := by
  rw [donor,Matrix.mul_sub,omega_H1 b u]

end Brent.Paper2.Nonlinear.PhysicalSource

namespace Brent.Paper2.Nonlinear.Receiving.SourceTangentAtZero
open PhysicalSource
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem row_neg_transpose (b : Base K) (h : Fin 4) :
    row b h= -(omega b*receiver b h).transpose := by
  rw [Matrix.transpose_mul,omega_transpose,Matrix.mul_neg]
  ext i j
  simp [row,Matrix.neg_apply]

theorem row0_paired (b : Base K) (u : UnitOpen b) :
    row b 0= -(pairedReceiver0 b).transpose := by
  rw [row_neg_transpose,omega_receiver0 b u]

theorem row1_paired (b : Base K) (u : UnitOpen b) :
    row b 1= -(pairedReceiver1 b).transpose := by
  rw [row_neg_transpose,omega_receiver1 b u]

end Brent.Paper2.Nonlinear.Receiving.SourceTangentAtZero
