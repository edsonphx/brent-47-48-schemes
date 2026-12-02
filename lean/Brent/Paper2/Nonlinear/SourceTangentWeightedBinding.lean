import Brent.Paper2.Nonlinear.SourceAffineBinding
import Brent.Paper2.Nonlinear.SourceAlternatingWeighted
import Brent.Paper2.Nonlinear.SourceTangentWeightedData
import Brent.Paper2.Nonlinear.SourceTangentPairingRows
import Brent.Paper2.Nonlinear.Pairing0

/-! Bind the original weighted source to its compact alternating form.
The archived eta denominator may vanish. No r unit is used in this
binding; the scalar identity is proved before any source cancellation. -/
namespace Brent.Paper2.Nonlinear.SourceAlternating
open PhysicalSource ReducedSourcePairing
open Receiving.EtaDivisionData Receiving.EtaPolynomialFactorization
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem eta_coefficient (b : Base K) :
    cgDen b*sumCoefficient b-cgNum b*squareCoefficient b+
      sourceFactor b*graphScalar b = etaDen b := by
  rw [etaDen_factorization]
  simp only [sumCoefficient, squareCoefficient, sourceFactor,
    graphScalar, cgNum, cgDen, PhysicalSource.L,
    denominatorPiece10, denominatorPiece16, denominatorPiece17,
    denominatorPiece18, commonQuadratic, j5, j6, j12, j13, k]
  ring

theorem polynomialScale_eta (b : Base K) :
    polynomialScale b =
      b.A*sourceFactor b*pairingScalar b*etaDen b := by
  unfold polynomialScale
  rw [eta_coefficient]

end Brent.Paper2.Nonlinear.SourceAlternating

namespace Brent.Paper2.Nonlinear.Receiving.SourceTangentAtZero
open PhysicalSource GraphReflection SourceAlternating
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem cross_row_swap (b : Base K) (u : UnitOpen b) :
    row b 1*donor b 0 = row b 0*donor b 1 := by
  have hp : (donor b 0).transpose*omega b*receiver b 1 =
      (donor b 1).transpose*omega b*receiver b 0 := pairing0 b u
  have ht := congrArg Matrix.transpose hp
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
    omega_transpose, Matrix.mul_neg, Matrix.neg_mul] at ht
  simpa only [row, mul_assoc, neg_inj] using ht

theorem weighted_eq_rawZ (b : Base K) (u : UnitOpen b) :
    weighted b = SourceAffineBinding.rawZ b := by
  change row b 0*donor b 0-cg b • (row b 1*donor b 0)-
      b.A • (row b 1*donor b 1) =
    row b 0*donor b 0-cg b • (row b 0*donor b 1)-
      b.A • (row b 1*donor b 1)
  rw [cross_row_swap b u]

theorem weighted_scale_binding (b : Base K) (u : UnitOpen b)
    (hx : xN b ≠ 0) :
    SourceAffineBinding.zWeight b*
        (b.A*ReducedSourcePairing.sourceFactor b*
          SourceAlternating.pairingScalar b*EtaDivisionData.etaDen b) =
      weightedScalar b := by
  have hd : xN b = -SourceAlternating.cgDen b := by
    simp [xN, BN, SourceAlternating.cgDen]
    ring
  have hc : SourceAlternating.cgDen b ≠ 0 := by
    intro h
    apply hx
    rw [hd, h, neg_zero]
  unfold weightedScalar
  rw [hd]
  simp only [SourceAffineBinding.zWeight, SourceAffineBinding.recDen,
    SourceAffineBinding.donDen, SourceAlternating.rdFactor,
    SourceEvenDet.recvDen, DonorPolynomial.denominator,
    DonorPolynomial.graphDen, ReducedSourcePairing.sourceFactor,
    SourceAlternating.pairingScalar, sourceDen]
  field_simp [u.A, u.T, u.A1, u.k, u.sr, u.sr1, u.z, u.z1,
    u.z2, u.w, u.wz, u.G, hc]
  ring

/-- The exact physical weighted matrix, with eta retained as a scalar. -/
theorem weighted_binding (b : Base K) (u : UnitOpen b)
    (hx : xN b ≠ 0) : weighted b = sparseWeighted b := by
  have hc : SourceAlternating.cgDen b ≠ 0 := by
    have hd : xN b = -SourceAlternating.cgDen b := by
      simp [xN, BN, SourceAlternating.cgDen]
      ring
    intro h
    apply hx
    rw [hd, h, neg_zero]
  rw [weighted_eq_rawZ b u, SourceAffineBinding.raw_z_binding b u hc,
    zNumer_polynomial_factor, polynomialScale_eta]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  rw [weighted_scale_binding b u hx]
  rfl

end Brent.Paper2.Nonlinear.Receiving.SourceTangentAtZero
