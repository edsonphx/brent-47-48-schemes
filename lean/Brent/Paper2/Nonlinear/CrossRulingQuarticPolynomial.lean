import Brent.Paper2.Nonlinear.CrossRulingCubicPolynomial
import Brent.Paper2.Nonlinear.CrossRulingReferencePencils
import Brent.Paper2.Nonlinear.CrossRulingTraceCertificates
import Brent.Paper2.Nonlinear.CrossRulingProductBlocks
import Brent.Paper2.Nonlinear.SpectralQuarticDefect
import Mathlib.Algebra.MvPolynomial.Eval

/-! Exact parity-quartic divisibility for the original graph-rank pencils.

Complementary trace identities and the original affine inverse pencils
prove the quartic defect in the free polynomial ring. The proved identity
is then evaluated at residue-field coordinates before the pointwise
original determinant-cubic certificate is used. Thus no cancellation is
performed after specialization, including at zeros of an affine scalar.
No characteristic-zero identity is inferred from this residue certificate.
-/
namespace Brent.Paper2.Nonlinear.CrossRulingQuarticCertificate
open CrossRuling CrossRulingCubicCertificate CrossRulingReferencePencils
open CrossRulingTraceCertificates
open scoped BigOperators

local instance : Fact (Nat.Prime 1021) := ⟨by decide +kernel⟩

def rightProduct (c d : F) : M 8 :=
  (reference849.r+d • reference849.u)*(reference837.j0+c • reference837.j1)

def leftProduct (c d : F) : M 8 :=
  (reference837.r+c • reference837.u)*(reference849.j0+d • reference849.j1)

noncomputable section

private def freeDeterminantGap : Free :=
  (freeReceiving849 0-freeReceiving837 0).det-
    (freeReceiving849 1-freeReceiving837 1).det

private theorem determinant_difference_symm {R : Type*} [CommRing R]
    (A B : Matrix (Fin 4) (Fin 4) R) : (A-B).det=(B-A).det := by
  rw [← neg_sub B A,Matrix.det_neg]
  norm_num

private theorem free_right_charpoly_difference :
    (freeReceiving849 0*freeInverse837 0).charpoly-
      (freeReceiving849 1*freeInverse837 1).charpoly=
        Polynomial.C ((791 : Free)*freeDeterminantGap)*Polynomial.X^2 := by
  apply SpectralQuarticDefect.difference_of_affine_inverses
    (freeReceiving837 0) (freeReceiving837 1)
    (freeReceiving849 0) (freeReceiving849 1)
    (freeInverse837 0) (freeInverse837 1)
    (freeInverse849 0) (freeInverse849 1)
    freeQ freeR 791 freeQ_ne_zero freeR_ne_zero
    (free837_inverse 0).1 (free837_inverse 1).1
    (free837_inverse 0).2 (free837_inverse 1).2
    (free849_inverse 0).1 (free849_inverse 1).1
    (free837_inverse_determinant 0) (free837_inverse_determinant 1)
  · rw [free849_determinant,free849_determinant]
  · simpa only [freeReceiving849,freeInverse837,mappedPencil,mappedInverse] using
      mapped_right_trace (MvPolynomial.C : F →+* Free) (MvPolynomial.X 0) (MvPolynomial.X 1)
  · simpa only [freeReceiving837,freeInverse849,mappedPencil,mappedInverse] using
      mapped_left_trace (MvPolynomial.C : F →+* Free) (MvPolynomial.X 0) (MvPolynomial.X 1)

private theorem free_left_charpoly_difference :
    (freeReceiving837 0*freeInverse849 0).charpoly-
      (freeReceiving837 1*freeInverse849 1).charpoly=
        Polynomial.C ((215 : Free)*freeDeterminantGap)*Polynomial.X^2 := by
  have h := SpectralQuarticDefect.difference_of_affine_inverses
    (freeReceiving849 0) (freeReceiving849 1)
    (freeReceiving837 0) (freeReceiving837 1)
    (freeInverse849 0) (freeInverse849 1)
    (freeInverse837 0) (freeInverse837 1)
    freeR freeQ 215 freeR_ne_zero freeQ_ne_zero
    (free849_inverse 0).1 (free849_inverse 1).1
    (free849_inverse 0).2 (free849_inverse 1).2
    (free837_inverse 0).1 (free837_inverse 1).1
    (free849_inverse_determinant 0) (free849_inverse_determinant 1)
    (by rw [free837_determinant,free837_determinant])
    (by simpa only [freeReceiving837,freeInverse849,mappedPencil,mappedInverse] using
      mapped_left_trace (MvPolynomial.C : F →+* Free) (MvPolynomial.X 0) (MvPolynomial.X 1))
    (by simpa only [freeReceiving849,freeInverse837,mappedPencil,mappedInverse] using
      mapped_right_trace (MvPolynomial.C : F →+* Free) (MvPolynomial.X 0) (MvPolynomial.X 1))
  rw [determinant_difference_symm (freeReceiving837 0) (freeReceiving849 0),
    determinant_difference_symm (freeReceiving837 1) (freeReceiving849 1)] at h
  exact h

private def coordinateEvaluation (c d : F) : Free →+* F := MvPolynomial.eval ![c,d]

private theorem evaluate_pencil (c d : F) (r : Ref) (g i : Fin 2) :
    (mappedPencil (MvPolynomial.C : F →+* Free) r g (MvPolynomial.X i)).map
        (coordinateEvaluation c d)=block (r.r+(![c,d] i) • r.u) g := by
  ext j k
  change (coordinateEvaluation c d)
    (MvPolynomial.C (block r.r g j k)+
      MvPolynomial.X i*MvPolynomial.C (block r.u g j k))=
        block r.r g j k+(![c,d] i)*block r.u g j k
  simp [coordinateEvaluation]

private theorem evaluate_inverse (c d : F) (r : Ref) (g i : Fin 2) :
    (mappedInverse (MvPolynomial.C : F →+* Free) r g (MvPolynomial.X i)).map
        (coordinateEvaluation c d)=block (r.j0+(![c,d] i) • r.j1) g := by
  ext j k
  change (coordinateEvaluation c d)
    (MvPolynomial.C (block r.j0 g j k)+
      MvPolynomial.X i*MvPolynomial.C (block r.j1 g j k))=
        block r.j0 g j k+(![c,d] i)*block r.j1 g j k
  simp [coordinateEvaluation]

private theorem evaluate_right_product (c d : F) (g : Fin 2) :
    (freeReceiving849 g*freeInverse837 g).map (coordinateEvaluation c d)=
      block (rightProduct c d) g := by
  rw [Matrix.map_mul]
  simp only [freeReceiving849,freeInverse837,evaluate_pencil,evaluate_inverse,
    Matrix.cons_val_one,Matrix.cons_val_zero,rightProduct,
    CrossRulingProductBlocks.right_product_blocks,
    CrossRulingReferenceBlocks.block_add,CrossRulingReferenceBlocks.block_smul]

private theorem evaluate_left_product (c d : F) (g : Fin 2) :
    (freeReceiving837 g*freeInverse849 g).map (coordinateEvaluation c d)=
      block (leftProduct c d) g := by
  rw [Matrix.map_mul]
  simp only [freeReceiving837,freeInverse849,evaluate_pencil,evaluate_inverse,
    Matrix.cons_val_one,Matrix.cons_val_zero,leftProduct,
    CrossRulingProductBlocks.left_product_blocks,
    CrossRulingReferenceBlocks.block_add,CrossRulingReferenceBlocks.block_smul]

private theorem evaluate_difference_determinant (c d : F) (g : Fin 2) :
    (coordinateEvaluation c d) ((freeReceiving849 g-freeReceiving837 g).det)=
      (block (reference849.r+d • reference849.u-
        (reference837.r+c • reference837.u)) g).det := by
  rw [(coordinateEvaluation c d).map_det]
  change ((freeReceiving849 g-freeReceiving837 g).map (coordinateEvaluation c d)).det=_
  rw [Matrix.map_sub (coordinateEvaluation c d) (map_sub (coordinateEvaluation c d))]
  simp only [freeReceiving849,freeReceiving837,evaluate_pencil,
    Matrix.cons_val_one,Matrix.cons_val_zero,CrossRulingReferenceBlocks.block_sub]

/-- Evaluation precedes use of the residue-field cubic identity. -/
private theorem evaluate_determinant_gap (c d : F) :
    (coordinateEvaluation c d) freeDeterminantGap=referenceCubic c d := by
  unfold freeDeterminantGap
  rw [map_sub,evaluate_difference_determinant,evaluate_difference_determinant,
    ← SmallDet.det4_eq,← SmallDet.det4_eq]
  exact reference_cubic c d

/-- The full right characteristic-quartic defect at arbitrary field coordinates. -/
theorem right_charpoly_difference (c d : F) :
    (block (rightProduct c d) 0).charpoly-(block (rightProduct c d) 1).charpoly=
      Polynomial.C ((791 : F)*referenceCubic c d)*Polynomial.X^2 := by
  have h := SpectralQuarticDefect.map_charpoly_difference
    (coordinateEvaluation c d)
    (freeReceiving849 0*freeInverse837 0) (freeReceiving849 1*freeInverse837 1)
    ((791 : Free)*freeDeterminantGap) free_right_charpoly_difference
  rw [evaluate_right_product,evaluate_right_product,map_mul,map_ofNat,
    evaluate_determinant_gap] at h
  exact h

/-- The opposite original product has the reciprocal reference determinant215. -/
theorem left_charpoly_difference (c d : F) :
    (block (leftProduct c d) 0).charpoly-(block (leftProduct c d) 1).charpoly=
      Polynomial.C ((215 : F)*referenceCubic c d)*Polynomial.X^2 := by
  have h := SpectralQuarticDefect.map_charpoly_difference
    (coordinateEvaluation c d)
    (freeReceiving837 0*freeInverse849 0) (freeReceiving837 1*freeInverse849 1)
    ((215 : Free)*freeDeterminantGap) free_left_charpoly_difference
  rw [evaluate_left_product,evaluate_left_product,map_mul,map_ofNat,
    evaluate_determinant_gap] at h
  exact h

private theorem coefficient_difference (A B : M 4) (a : F)
    (h : A.charpoly-B.charpoly=Polynomial.C a*Polynomial.X^2) (i : Fin 5) :
    SmallDet.coeff A i.val-SmallDet.coeff B i.val=if i=2 then a else 0 := by
  have hc := congrArg (fun p : Polynomial F => p.coeff i.val) h
  dsimp only at hc
  rw [Polynomial.coeff_sub,← SmallDet.coeff_eq A i,← SmallDet.coeff_eq B i] at hc
  fin_cases i <;> simpa [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow] using hc

theorem right_det4_difference (c d : F) :
    SmallDet.det4 (block (rightProduct c d) 0)-
      SmallDet.det4 (block (rightProduct c d) 1) = 0 := by
  have h := coefficient_difference _ _ _ (right_charpoly_difference c d) (0 : Fin 5)
  simpa [SmallDet.coeff] using h

theorem right_c1_difference (c d : F) :
    SmallDet.c1 (block (rightProduct c d) 0)-
      SmallDet.c1 (block (rightProduct c d) 1) = 0 := by
  have h := coefficient_difference _ _ _ (right_charpoly_difference c d) (1 : Fin 5)
  simpa [SmallDet.coeff] using h

theorem right_c2_difference (c d : F) :
    SmallDet.c2 (block (rightProduct c d) 0)-
      SmallDet.c2 (block (rightProduct c d) 1) = (-230 : F)*referenceCubic c d := by
  have h := coefficient_difference _ _ _ (right_charpoly_difference c d) (2 : Fin 5)
  simpa [SmallDet.coeff,show (791 : F)=(-230 : F) by decide +kernel] using h

theorem right_c3_difference (c d : F) :
    SmallDet.c3 (block (rightProduct c d) 0)-
      SmallDet.c3 (block (rightProduct c d) 1) = 0 := by
  have h := coefficient_difference _ _ _ (right_charpoly_difference c d) (3 : Fin 5)
  simpa [SmallDet.coeff] using h

theorem right_coefficient_difference (c d : F) (i : Fin 5) :
    SmallDet.coeff (block (rightProduct c d) 0) i.val-
      SmallDet.coeff (block (rightProduct c d) 1) i.val =
        if i=2 then (-230 : F)*referenceCubic c d else 0 := by
  fin_cases i
  · simpa [SmallDet.coeff] using
      right_det4_difference c d
  · simpa [SmallDet.coeff] using
      right_c1_difference c d
  · simpa [SmallDet.coeff] using
      right_c2_difference c d
  · simpa [SmallDet.coeff] using
      right_c3_difference c d
  · simp [SmallDet.coeff]

theorem left_det4_difference (c d : F) :
    SmallDet.det4 (block (leftProduct c d) 0)-
      SmallDet.det4 (block (leftProduct c d) 1) = 0 := by
  have h := coefficient_difference _ _ _ (left_charpoly_difference c d) (0 : Fin 5)
  simpa [SmallDet.coeff] using h

theorem left_c1_difference (c d : F) :
    SmallDet.c1 (block (leftProduct c d) 0)-
      SmallDet.c1 (block (leftProduct c d) 1) = 0 := by
  have h := coefficient_difference _ _ _ (left_charpoly_difference c d) (1 : Fin 5)
  simpa [SmallDet.coeff] using h

theorem left_c2_difference (c d : F) :
    SmallDet.c2 (block (leftProduct c d) 0)-
      SmallDet.c2 (block (leftProduct c d) 1) = (215 : F)*referenceCubic c d := by
  have h := coefficient_difference _ _ _ (left_charpoly_difference c d) (2 : Fin 5)
  simpa [SmallDet.coeff] using h

theorem left_c3_difference (c d : F) :
    SmallDet.c3 (block (leftProduct c d) 0)-
      SmallDet.c3 (block (leftProduct c d) 1) = 0 := by
  have h := coefficient_difference _ _ _ (left_charpoly_difference c d) (3 : Fin 5)
  simpa [SmallDet.coeff] using h

theorem left_coefficient_difference (c d : F) (i : Fin 5) :
    SmallDet.coeff (block (leftProduct c d) 0) i.val-
      SmallDet.coeff (block (leftProduct c d) 1) i.val =
        if i=2 then (215 : F)*referenceCubic c d else 0 := by
  fin_cases i
  · simpa [SmallDet.coeff] using
      left_det4_difference c d
  · simpa [SmallDet.coeff] using
      left_c1_difference c d
  · simpa [SmallDet.coeff] using
      left_c2_difference c d
  · simpa [SmallDet.coeff] using
      left_c3_difference c d
  · simp [SmallDet.coeff]

/-- The sole coefficient difference clears against the original left
reference determinant; there is no affine denominator to cancel. -/
theorem right_middle_denominator_cleared (c d : F) :
    SmallDet.det4 (block reference837.r 0)*
      (SmallDet.c2 (block (rightProduct c d) 0)-
        SmallDet.c2 (block (rightProduct c d) 1)) = referenceCubic c d := by
  rw [right_c2_difference,reference837_determinant,← mul_assoc,
    show (182 : F)*(-230 : F)=1 by decide +kernel,one_mul]

theorem left_middle_denominator_cleared (c d : F) :
    SmallDet.det4 (block reference849.r 0)*
      (SmallDet.c2 (block (leftProduct c d) 0)-
        SmallDet.c2 (block (leftProduct c d) 1)) = referenceCubic c d := by
  rw [left_c2_difference,reference849_determinant,← mul_assoc,
    show (19 : F)*(215 : F)=1 by decide +kernel,one_mul]

/-- The full characteristic quartics agree on the actual determinant cubic. -/
theorem parity_quartics_of_cubic (c d : F) (h : referenceCubic c d=0) :
    (∀ i : Fin 5, SmallDet.coeff (block (rightProduct c d) 0) i.val=
      SmallDet.coeff (block (rightProduct c d) 1) i.val) ∧
    (∀ i : Fin 5, SmallDet.coeff (block (leftProduct c d) 0) i.val=
      SmallDet.coeff (block (leftProduct c d) 1) i.val) := by
  constructor
  · intro i
    apply sub_eq_zero.mp
    rw [right_coefficient_difference,h,mul_zero]
    split <;> rfl
  · intro i
    apply sub_eq_zero.mp
    rw [left_coefficient_difference,h,mul_zero]
    split <;> rfl

end
end Brent.Paper2.Nonlinear.CrossRulingQuarticCertificate
