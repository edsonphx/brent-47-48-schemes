import Brent.Paper2.Nonlinear.Agent130MarkedRows

/-! Exact polynomial parity and reference-cubic binding for the four
marked odd entries. Unlike the earlier evaluated block identities,
these identities hold in Polynomial K before substituting any root.
The final odd divisibilities are not asserted. -/
namespace Brent.Paper2.Nonlinear.Agent146FourEntryClosure
open Residual Receiving
open RelativeSourceSubstitution (K ctx)
open RelativeGraphSource (movingBase)
open RelativeReceivingRoot (actualSource actualInput block4)
open ActualReceiverAffine (N cubic)
open ActualReceiverRemainder (M PM left)
open ActualReceiverBlockCertificate (blockAdj blockNumerator)
open Agent130MarkedRows (P4 pencilBlock oddUpper smallNumerator compactNumerator
  compactEntry entry left_even)
open CubicBalance (even block_mul block_add block_sub block_smul)
noncomputable section
local notation "b" => movingBase
local notation "u" => actualInput.u
local notation "a" => actualInput.a

/-- The actual polynomial reference is precisely the pencil used
to construct the formal cubic, not merely a pencil agreeing at its root. -/
theorem reference_pencil_exact :
    N 1 = RelativeReceivingRoot.pencil
      (RelativeReceivingRoot.offset actualSource u a)
      (RelativeReceivingRoot.slope actualSource) := by
  have ha : ReceiverAffine.A b u a 1 =
      RelativeReceivingRoot.offset actualSource u a := by
    simp only [ReceiverAffine.A, show (1 : Fin 4) ≠ 0 by decide,
      if_false, if_pos rfl, ReceiverAffine.evenS]
    <;> rfl
  have hc : ReceiverAffine.C b u a 1 =
      RelativeReceivingRoot.slope actualSource := by
    simp only [ReceiverAffine.C, show (1 : Fin 4) ≠ 0 by decide,
      if_false, if_pos rfl]
    <;> rfl
  rw [N, ReceiverAffine.P, ha, hc]

/-- Exact coefficient-level binding of the determinant difference.
In particular the discrepancy of the two reference cofactors is
the actual cubic itself, not just an expression vanishing at the mark. -/
theorem cubic_is_reference_det_difference :
    cubic = (block4 (N 1) 0).det - (block4 (N 1) 1).det := by
  rw [ActualReceiverAffine.cubic, RelativeReceivingRoot.p,
    RelativeReceivingRoot.map_cubicPolynomial,
    RelativeReceivingRoot.coeff0_emb, RelativeReceivingRoot.coeff1_emb]
  change RelativeReceivingRoot.cubicPolynomial
    (RelativeReceivingRoot.offset actualSource u a)
    (RelativeReceivingRoot.slope actualSource) = _
  simp only [RelativeReceivingRoot.cubicPolynomial,
    ← reference_pencil_exact, SmallDet.det4_eq]

/-- The discrepancy of the two four-dimensional cofactor products
is an explicit multiple of the physical cubic. -/
theorem reference_cofactor_difference :
    block4 (N 1) 0 * (block4 (N 1) 0).adjugate -
      block4 (N 1) 1 * (block4 (N 1) 1).adjugate =
    cubic • (1 : P4) := by
  rw [Matrix.mul_adjugate, Matrix.mul_adjugate,
    cubic_is_reference_det_difference, sub_smul]

private def OddDiag (T : M) : Prop := ∀ g : Fin 2, block T g = 0

private theorem odd_add {T U : M} (hT : OddDiag T) (hU : OddDiag U) :
    OddDiag (T+U) := by
  intro g
  rw [block_add, hT g, hU g, add_zero]

private theorem odd_sub {T U : M} (hT : OddDiag T) (hU : OddDiag U) :
    OddDiag (T-U) := by
  intro g
  rw [block_sub, hT g, hU g, sub_zero]

private theorem odd_smul (c : K) {T : M} (hT : OddDiag T) :
    OddDiag (c • T) := by
  intro g
  rw [block_smul, hT g, smul_zero]

private theorem even_mul_odd {T U : M} (hT : even T) (hU : OddDiag U) :
    OddDiag (T*U) := by
  intro g
  rw [block_mul _ _ hT, hU g, mul_zero]

private theorem source_odd (h : Fin 2) :
    OddDiag (PhysicalSource.R b.physical (ActualNumerators.oddIndex h)) := by
  intro g
  ext i j
  fin_cases h <;> fin_cases g <;> fin_cases i <;> fin_cases j <;>
    norm_num [block, PhysicalSource.R, PhysicalSource.graded,
      ActualNumerators.oddIndex, Fin.ofNat]

private theorem correction_odd (i : Fin 3) (h : Fin 2) :
    OddDiag (Receiving.ActualOddElimination.B b i h) := by
  intro g
  change CubicBalance.blockAt
    (ActualDonorDivision.fullMix b (DonorDivisionActualCoefficients.boundaryMatrix b i) h) g g = 0
  rw [ActualDonorDivision.fullMix_block, if_pos rfl]

private theorem combination_odd (h : Fin 2) :
    OddDiag (ReceiverAffine.combination b h) := by
  unfold ReceiverAffine.combination
  exact odd_add (odd_smul _ (correction_odd 0 h))
    (odd_smul _ (correction_odd 2 h))

private theorem left_pencil_even : even (ReceiverAffine.evenS b u a) := by
  change even left
  exact left_even

private theorem X_even : even (X b) :=
  CubicBalance.even_X b RelativeActualPair.donor_det_nonzero

private theorem odd0_diag (h : Fin 2) :
    OddDiag (ReceiverAffine.odd0 b u a h) := by
  unfold ReceiverAffine.odd0
  exact odd_sub
    (odd_add
      (odd_smul _ (even_mul_odd left_pencil_even (source_odd h)))
      (even_mul_odd left_pencil_even (odd_smul _ (correction_odd 0 h))))
    (odd_smul _ (combination_odd h))

private theorem odd1_diag (h : Fin 2) :
    OddDiag (ReceiverAffine.odd1 b u a h) := by
  unfold ReceiverAffine.odd1
  exact odd_add
    (odd_add
      (odd_smul _ (even_mul_odd left_pencil_even (source_odd h)))
      (even_mul_odd left_pencil_even (correction_odd 2 h)))
    (odd_smul _ (even_mul_odd X_even (combination_odd h)))

private theorem pencil_diag_of_coeffs (A C : M) (hA : OddDiag A)
    (hC : OddDiag C) (g : Fin 2) :
    pencilBlock (RelativeReceivingRoot.pencil A C) g g = 0 := by
  ext i j
  have ha := congrFun (congrFun (hA g) i) j
  have hc := congrFun (congrFun (hC g) i) j
  change Polynomial.C (block A g i j) +
    Polynomial.C (block C g i j) * Polynomial.X = 0
  change block A g i j = 0 at ha
  change block C g i j = 0 at hc
  rw [ha, hc, map_zero, zero_mul, zero_add]

/-- The physical odd pencils have zero diagonal blocks identically
as polynomials; no cubic reduction or marked specialization is used. -/
theorem odd_pencil_diag_exact (h : Fin 2) (g : Fin 2) :
    pencilBlock (N (ActualNumerators.oddIndex h)) g g = 0 := by
  fin_cases h
  · change pencilBlock (N 2) g g = 0
    simpa only [N, ReceiverAffine.P, ReceiverAffine.A, ReceiverAffine.C,
      show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide,
      if_false, if_pos rfl] using
      pencil_diag_of_coeffs _ _ (odd0_diag 0) (odd1_diag 0) g
  · change pencilBlock (N 3) g g = 0
    simpa only [N, ReceiverAffine.P, ReceiverAffine.A, ReceiverAffine.C,
      show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide,
      show (3 : Fin 4) ≠ 2 by decide, if_false] using
      pencil_diag_of_coeffs _ _ (odd0_diag 1) (odd1_diag 1) g

private theorem polynomial_block_mul (A B : PM) (g h : Fin 2) :
    pencilBlock (A*B) g h =
      pencilBlock A g 0 * pencilBlock B 0 h +
      pencilBlock A g 1 * pencilBlock B 1 h := by
  ext i j
  fin_cases g <;> fin_cases h <;> fin_cases i <;> fin_cases j <;>
    norm_num [pencilBlock, Matrix.mul_apply, Matrix.add_apply,
      Fin.sum_univ_succ, Fin.ofNat] <;> ring

private theorem polynomial_block_sub (A B : PM) (g h : Fin 2) :
    pencilBlock (A-B) g h =
      pencilBlock A g h - pencilBlock B g h := rfl

private theorem cofactor_off (A : PM) :
    pencilBlock (blockAdj A) 1 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pencilBlock, blockAdj, Fin.ofNat]

private theorem cofactor_lower (A : PM) :
    pencilBlock (blockAdj A) 1 1 = (block4 A 1).adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    rfl

private theorem upper_triple_exact (U V J : PM)
    (hU : pencilBlock U 0 0 = 0) :
    pencilBlock (U * blockAdj J * V) 0 0 =
      pencilBlock U 0 1 * (block4 J 1).adjugate * pencilBlock V 1 0 := by
  rw [polynomial_block_mul, polynomial_block_mul U (blockAdj J) 0 0,
    polynomial_block_mul U (blockAdj J) 0 1]
  simp only [hU, cofactor_off, cofactor_lower, zero_mul, mul_zero,
    zero_add, add_zero]

/-- The four-block reduction is an exact identity in the full
polynomial ring. Both the omitted parity paths are identically zero. -/
theorem oddUpper_exact :
    oddUpper = block4 (blockNumerator 2 3) 0 := by
  have h2 : pencilBlock (N 2) 0 0 = 0 := odd_pencil_diag_exact 0 0
  have h3 : pencilBlock (N 3) 0 0 = 0 := odd_pencil_diag_exact 1 0
  change oddUpper = pencilBlock (blockNumerator 2 3) 0 0
  unfold oddUpper blockNumerator
  rw [polynomial_block_sub, upper_triple_exact _ _ _ h2,
    upper_triple_exact _ _ _ h3]

/-- No additional multiple of the cubic is introduced by the
compact four-entry certificate: the original polynomials agree. -/
theorem compactNumerator_exact : compactNumerator = smallNumerator := by
  unfold compactNumerator smallNumerator
  rw [oddUpper_exact]

theorem compactEntry_exact (j : Fin 4) : compactEntry j = entry j := by
  unfold compactEntry entry
  rw [compactNumerator_exact]

end
end Brent.Paper2.Nonlinear.Agent146FourEntryClosure
