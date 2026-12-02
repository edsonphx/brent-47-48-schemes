import Brent.Paper2.Nonlinear.ReceivingAnchorCertificates
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

set_option Elab.async false

/-! Direct finite-field certificates for the original modular receiving
anchor. Every matrix identity is checked in the target field; the function
`red` is only numerical reduction of the displayed rational constants. -/
namespace Brent.Paper2.Nonlinear.Receiving
open PhysicalSource

abbrev F := ZMod 3943
local instance anchorCertificatePrime : Fact (Nat.Prime 3943) := ⟨by norm_num⟩
def red (q : Rat) : F := (q.num : F)/(q.den : F)
def anchorSourceF : Source F :=
  ⟨⟨3,5,6,3,-6,-5/2⟩,fun j => red (anchorEta j)⟩
def anchorInputF : Input F := ⟨1,red anchorInput.a,red anchorInput.b⟩

def anchorDonorInverseF : M8 (K := F) := anchorDonorInverse.map red
def anchorXMatrixF : M8 (K := F) := anchorXMatrix.map red
def anchorQMatrixF : M8 (K := F) := anchorQMatrix.map red
def anchorSMatrixF : M8 (K := F) := anchorSMatrix.map red
def anchorSInverseF : M8 (K := F) := anchorSInverse.map red

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem anchor_donor_inverse_left_f :
    anchorDonorInverseF * D anchorSourceF.base.physical 1 = 1 := by
  apply Matrix.ext
  intro i
  fin_cases i <;> decide +kernel

theorem anchor_donor_inverse_f :
    inv (D anchorSourceF.base.physical 1) = anchorDonorInverseF :=
  inv_of_left _ _ anchor_donor_inverse_left_f

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem anchor_cg_f : cg anchorSourceF.base.physical = red (-4778/325) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem anchor_x_matrix_f : X anchorSourceF.base = anchorXMatrixF := by
  rw [X,anchor_donor_inverse_f]
  apply Matrix.ext
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem anchor_q_matrix_f : Q anchorSourceF.base = anchorQMatrixF := by
  rw [Q,anchor_x_matrix_f,anchor_cg_f]
  apply Matrix.ext
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem anchor_ruling_f : ∀ i : Fin 2,
    ruling anchorSourceF.base (gauge anchorSourceF.base) i = red (anchorRuling i) := by
  simp only [ruling,quarticRemainder,anchor_x_matrix_f,anchor_cg_f]
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem anchor_s_matrix_f : S anchorSourceF anchorInputF = anchorSMatrixF := by
  have hp := funext anchor_ruling_f
  simp only [S,hp,anchor_q_matrix_f,anchor_x_matrix_f]
  apply Matrix.ext
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem anchor_s_inverse_left_f :
    anchorSInverseF * S anchorSourceF anchorInputF = 1 := by
  rw [anchor_s_matrix_f]
  apply Matrix.ext
  intro i
  fin_cases i <;> decide +kernel

theorem anchor_s_inverse_f : inv (S anchorSourceF anchorInputF) = anchorSInverseF :=
  inv_of_left _ _ anchor_s_inverse_left_f

end Brent.Paper2.Nonlinear.Receiving
