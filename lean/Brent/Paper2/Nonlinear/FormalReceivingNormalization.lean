import Brent.Paper2.Nonlinear.ReceivingNormalizationCertificate
import Brent.Paper2.Nonlinear.MarkedReceivingCoefficients
import Brent.Paper2.Residual.ActualReceivingMatrices

/-! Nonsingularity of the original normalization over the original
selected formal receiving source. Only the two even receiving slices
are needed. Their regularity follows directly from the checked source
and selected-root regularity, without the odd eta or cyclic-rank
reconstruction. The exact rational Bezout certificate supplies the
marked determinant, which descends through the original mark. -/
namespace Brent.Paper2.Nonlinear.MarkedDescentFinal
open MarkedDescentRoots
open Residual Receiving
open RelativeSourceSubstitution (ctx)
open RelativeGraphSource (movingBase ne_of_regular)
open RelativeReceivingRoot (actualSource actualInput)
open ActualReceiverRemainder (value iRef)
noncomputable section
local instance : DecidableEq FormalField := Classical.decEq _

abbrev FM := Matrix (Fin 8) (Fin 8) FormalField

def Z : FM := value 0*inv iRef
def normMatrix : FM := Z*Z+rootSum • Z+rootProduct • (1 : FM)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem anchorRef_nonzero : (receiving anchorSource anchorInput 1).det≠0 :=
  ReceivingNormalizationCertificate.reference_nonsingular

theorem sum_at : RegularAt.At ctx rootSum sum0 :=
  RegularAt.sub ctx (RegularAt.neg ctx RelativeMovingRegular.cg_regular)
    (RegularAt.mul ctx RelativeReceivingRoot.U_regular (RelativeReceivingRoot.ruling_regular 1))
theorem prod_at : RegularAt.At ctx rootProduct prod0 :=
  RegularAt.sub ctx
    (RegularAt.mul ctx RelativeReceivingRoot.U_regular (RelativeReceivingRoot.ruling_regular 0))
    RelativeMovingRegular.A_regular

private theorem anchor_multiplier_nonzero :
    (S anchorSource anchorInput).det≠0 := by
  have h := congrArg Matrix.det anchor_s_inverse_left
  rw [Matrix.det_mul,Matrix.det_one] at h
  intro hz
  rw [hz,mul_zero] at h
  exact zero_ne_one h

private theorem multiplier_at :
    RegularAt.MatAt ctx (L actualSource actualInput) (L anchorSource anchorInput) :=
  RegularAt.cache ctx (RegularAt.matrix_mul ctx RelativeReceivingRoot.Q_regular
    (RegularAt.matrix_inv ctx (RelativeReceivingRoot.S_regular actualInput.b)
      anchor_multiplier_nonzero))

private theorem mixed_coefficient_at :
    RegularAt.At ctx (mn actualSource actualInput) (mn anchorSource anchorInput) := by
  change RegularAt.At ctx
    (actualInput.a*rootSum+actualInput.b*rootProduct)
    (anchorInput.a*sum0+anchorInput.b*prod0)
  exact RegularAt.add ctx
    (RegularAt.mul ctx RelativeReceivingRoot.a_regular sum_at)
    (RegularAt.mul ctx RelativeReceivingRoot.b_regular prod_at)

private theorem even_zero_at :
    RegularAt.MatAt ctx (value 0) (receiving anchorSource anchorInput 0) := by
  simp only [value,receiving,cache_eq,if_pos rfl]
  exact RegularAt.matrix_add ctx (RelativeMovingRegular.receiver_regular 0)
    (RegularAt.matrix_mul ctx multiplier_at
      (RegularAt.matrix_add ctx
        (RegularAt.matrix_smul ctx RelativeReceivingRoot.a_regular
          (RelativeMovingRegular.donor_regular 0))
        (RegularAt.matrix_smul ctx mixed_coefficient_at
          (RelativeMovingRegular.donor_regular 1))))

private theorem even_one_at :
    RegularAt.MatAt ctx (value 1) (receiving anchorSource anchorInput 1) := by
  simp only [value,receiving,cache_eq,
    show (1 : Fin 4) ≠ 0 by decide,if_false,if_pos rfl]
  exact RegularAt.matrix_add ctx (RelativeMovingRegular.receiver_regular 1)
    (RegularAt.matrix_mul ctx multiplier_at
      (RegularAt.matrix_sub ctx
        (RegularAt.matrix_smul ctx RelativeReceivingRoot.b_regular
          (RelativeMovingRegular.donor_regular 0))
        (RegularAt.matrix_smul ctx RelativeReceivingRoot.a_regular
          (RelativeMovingRegular.donor_regular 1))))

theorem Z_regular : RegularAt.MatAt ctx Z Z0 :=
  RegularAt.matrix_mul ctx even_zero_at
    (RegularAt.matrix_inv ctx even_one_at anchorRef_nonzero)

theorem norm_regular : RegularAt.MatAt ctx normMatrix normMatrix0 :=
  RegularAt.matrix_add ctx
    (RegularAt.matrix_add ctx (RegularAt.matrix_mul ctx Z_regular Z_regular)
      (RegularAt.matrix_smul ctx sum_at Z_regular))
    (RegularAt.matrix_smul ctx prod_at (RegularAt.matrix_one ctx))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Independent rational anchor determinant, not a generic sample.
The two diagonal blocks also have nonzero residue 2887 mod 3943. -/
theorem norm_anchor_nonzero : normMatrix0.det≠0 :=
  ReceivingNormalizationCertificate.norm_matrix_nonsingular

theorem norm_nonzero : normMatrix.det≠0 := by
  apply ne_of_regular (q := normMatrix0.det) ?_ norm_anchor_nonzero
  obtain ⟨A,he,hm⟩ := RegularAt.matrix_lift ctx norm_regular
  exact ⟨A.det,
    by rw [RingHom.map_det,RingHom.mapMatrix_apply,he],
    by rw [RingHom.map_det,RingHom.mapMatrix_apply,hm]⟩

end
end Brent.Paper2.Nonlinear.MarkedDescentFinal
