import Brent.Paper2.Nonlinear.Agent105MarkedDefectClosure

/-! Agent 109: exact polynomial division in the physical affine
pencil. Bind the divisor to the two actual reference block
determinants, and record their explicit cofactor quotients. Transport
a raw degree-five quotient/remainder through the existing normalized
certificate without recomputing the degree-eight numerator.

The odd raw quotient itself is not asserted. In particular evaluation
at the marked root does not prove divisibility by the whole cubic
over the formal field, which already contains that root. -/
namespace Brent.Paper2.Nonlinear.Agent145PolynomialDivision

open Residual Receiving
open RelativeSourceSubstitution (K ctx)
open RelativeReceivingRoot (actualSource actualInput block4 pencil)
open ActualReceiverAffine (N cubic)
open ActualReceiverRemainder (PM left ev)
open ActualReceiverBlockCertificate (blockAdj blockNumerator)
open Agent105MarkedDefectClosure (normalizedPolynomialFor normalizedPolynomial Certificate FirstCertificate)
noncomputable section

abbrev P4 := Matrix (Fin 4) (Fin 4) (Polynomial K)

/-- This is a polynomial identity, before the marked-root evaluation. -/
theorem reference_pencil_binding :
    N 1 = pencil
      (RelativeReceivingRoot.offset actualSource (ctx.emb RelativeGraphSource.rulingU)
        (ctx.emb RelativeGraphSource.receivingA))
      (RelativeReceivingRoot.slope actualSource) := rfl

theorem cubic_eq_reference_difference :
    cubic = (block4 (N 1) 0).det - (block4 (N 1) 1).det := by
  rw [ActualReceiverAffine.cubic, RelativeReceivingRoot.p,
    RelativeReceivingRoot.map_cubicPolynomial,
    RelativeReceivingRoot.coeff0_emb, RelativeReceivingRoot.coeff1_emb,
    RelativeReceivingRoot.cubicPolynomial, SmallDet.det4_eq,
    SmallDet.det4_eq, ← reference_pencil_binding]

def referenceDet : Polynomial K := (block4 (N 1) 0).det

/-- Explicit quotient of the reference balance error in each block.
Only the second block has a nonzero quotient. -/
def referenceQuotient (g : Fin 2) : P4 :=
  if g = 0 then 0 else -(1 : P4)

theorem reference_right_division (g : Fin 2) :
    block4 (N 1) g * (block4 (N 1) g).adjugate -
      referenceDet • (1 : P4) = cubic • referenceQuotient g := by
  rw [Matrix.mul_adjugate]
  fin_cases g
  · simp [referenceDet, referenceQuotient]
  · change (block4 (N 1) 1).det • (1 : P4) -
        (block4 (N 1) 0).det • (1 : P4) = cubic • (-(1 : P4))
    rw [cubic_eq_reference_difference, smul_neg, sub_smul]
    abel

theorem reference_left_division (g : Fin 2) :
    (block4 (N 1) g).adjugate * block4 (N 1) g -
      referenceDet • (1 : P4) = cubic • referenceQuotient g := by
  rw [Matrix.adjugate_mul]
  simpa only [Matrix.mul_adjugate] using reference_right_division g

theorem reference_entry_division (g : Fin 2) (i j : Fin 4) :
    cubic ∣ (block4 (N 1) g * (block4 (N 1) g).adjugate -
      referenceDet • (1 : P4)) i j := by
  refine ⟨referenceQuotient g i j, ?_⟩
  simpa only [Matrix.smul_apply, smul_eq_mul] using
    congrFun (congrFun (reference_right_division g) i) j

/-- The marked value of the chosen common denominator is a unit,
using the existing characteristic-zero reference nonvanishing. -/
theorem referenceDet_marked_nonzero : ev referenceDet ≠ 0 := by
  change ev ((block4 (N 1) 0).det) ≠ 0
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  exact Agent97SquareRows.q_nonzero

/-- The actual three multipliers used by Agent105, applied equally
to a quotient and a remainder. No new physical coefficients. -/
def transport (P : PM) : PM :=
  ((left.adjugate.map (Polynomial.C : K →+* Polynomial K) * P) *
    blockAdj (N 1)) * left.map (Polynomial.C : K →+* Polynomial K)

theorem transport_add (P Q : PM) :
    transport (P + Q) = transport P + transport Q := by
  simp only [transport, Matrix.mul_add, Matrix.add_mul]

theorem transport_smul (c : Polynomial K) (P : PM) :
    transport (c • P) = c • transport P := by
  simp only [transport, Matrix.mul_smul, Matrix.smul_mul]

/-- Exact division transport: compute with the lower-degree raw
block numerator and reuse its quotient/remainder in the existing
normalized polynomial. The remainder need not be reduced again
for the identity to hold. -/
theorem normalized_division (i : Fin 4) (Q R : PM)
    (h : blockNumerator 2 i = cubic • Q + R) :
    normalizedPolynomialFor i = cubic • transport Q + transport R := by
  change transport (blockNumerator 2 i) = _
  rw [h, transport_add, transport_smul]

theorem normalized_exact_quotient (i : Fin 4) (Q : PM)
    (h : blockNumerator 2 i = cubic • Q) :
    normalizedPolynomialFor i = cubic • transport Q := by
  change transport (blockNumerator 2 i) = _
  rw [h, transport_smul]

/-- Adapter to the existing odd certificate, with explicit quotient
witnesses for each of the 28 required entries. This consumes a
characteristic-zero raw division identity, not an anchor value. -/
theorem certificate_of_raw_quotient (Q : PM)
    (h : blockNumerator 2 3 = cubic • Q) : Certificate := by
  have hn := normalized_exact_quotient 3 Q h
  intro i j _ _
  refine ⟨transport Q i j, ?_⟩
  change normalizedPolynomialFor 3 i j = _
  simpa only [Matrix.smul_apply, smul_eq_mul] using
    congrFun (congrFun hn i) j

/-- The same transport handles the first physical commutator, if its
raw quotient is supplied independently. -/
theorem firstCertificate_of_raw_quotient (Q : PM)
    (h : blockNumerator 2 0 = cubic • Q) : FirstCertificate := by
  have hn := normalized_exact_quotient 0 Q h
  intro i j _ _
  refine ⟨transport Q i j, ?_⟩
  simpa only [Matrix.smul_apply, smul_eq_mul] using
    congrFun (congrFun hn i) j

end
end Brent.Paper2.Nonlinear.Agent145PolynomialDivision
