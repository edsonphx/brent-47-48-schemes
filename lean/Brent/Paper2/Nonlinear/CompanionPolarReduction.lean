import Brent.Paper2.Nonlinear.CompanionAlternatingBlocks

/-! The original companion-reference tangent polar. Cyclicity removes
the skew intertwiner in each contraction, leaving a word independent
of the first reference. All normalizations use existing chart units. -/
namespace Brent.Paper2.Nonlinear.Receiving.CompanionPolarReduction

open PhysicalSource CubicBalance SourceAffineBinding SourceAlternating
open ActualAffineInverse ActualOddRulingDegree ActualDonorDivision
open ActualDonorCancellation DonorDivisionActualCoefficients
open TangentReferenceNormalization CompanionAlternatingBlocks
open TangentPolynomialCertificate TangentPolarReduction LeftScalar3
open PhysicalReference (refR)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def firstHalf (b : GraphBase K) (l m : K) : M8 (K:=K) :=
  R b.physical (ActualNumerators.oddIndex 0)*(padj (Gfull b l)*Lfull b l)*
      resolvedNumerator b m l 1-
    R b.physical (ActualNumerators.oddIndex 1)*(padj (Gfull b l)*Lfull b l)*
      resolvedNumerator b m l 0

def secondHalf (b : GraphBase K) (l m : K) : M8 (K:=K) :=
  resolvedNumerator b m l 0*
      ((padj (Gfull b l)*Lfull b l)*R b.physical (ActualNumerators.oddIndex 1))-
    resolvedNumerator b m l 1*
      ((padj (Gfull b l)*Lfull b l)*R b.physical (ActualNumerators.oddIndex 0))

def rightCoefficient (b : GraphBase K) (l : K) : M8 (K:=K) :=
  rightForm b (boundaryMatrix b 0)*(l • X b-b.A • (1 : M8 (K:=K)))+
    rightForm b (boundaryMatrix b 2)*
      ((l+cg b.physical) • (1 : M8 (K:=K))-X b)

def leftCoefficient (b : GraphBase K) (l : K) : M8 (K:=K) :=
  (l+cg b.physical) • leftForm b (weightedForm b) (etaMatrix b)-
    X b*leftForm b (weightedForm b) (etaMatrix b)+
    leftForm b (weightedForm b) (boundaryMatrix b 0)

def lowerAlternating (b : GraphBase K) : M4 (K:=K) :=
  TracefreeQuadraticDivision.rightForm (block (Om b.physical) 1)
    (DonorTracefreeContractions.lowerPair b) (etaMatrix b)

def upperAlternating (b : GraphBase K) : M4 (K:=K) :=
  TracefreeQuadraticDivision.leftForm (block (weightedForm b) 1)
    (DonorTracefreeContractions.upperPair b) (etaMatrix b)

theorem fixedV_expansion (b : GraphBase K) (l : K) (h : Fin 2) :
    CrossComplement.fixedV b l h=
      (l+cg b.physical) • normalizedMix b (etaMatrix b) h-
        X b*normalizedMix b (etaMatrix b) h+
        normalizedMix b (boundaryMatrix b 0) h := by
  simp only [CrossComplement.fixedV,V,E,Ba,normalizedMix,
    Matrix.add_mul,Matrix.sub_mul,Matrix.smul_mul,mul_assoc,add_smul]
  module

theorem firstHalf_normalized (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (l m : K) (hd : (D b.physical 1).det≠0) (href : (Lrow b 1).det≠0)
    (hr : b.r≠0) (he : EtaDivisionData.etaDen b.physical≠0)
    (hl : (shift (X b) l).det≠0) (hm : (shift (X b) m).det≠0) :
    firstHalf b l m=(pg b l*pg b m) •
      (inv (Om b.physical)*(inv (shift (X b) l)).transpose*
        rightCoefficient b l*inv (shift (X b) m)*D b.physical 1) := by
  rw [firstHalf,receiver_middle b u.physical l hd href hl 0,
    receiver_middle b u.physical l hd href hl 1,
    resolved_coefficient b u m l hd href hr he hm 1,
    resolved_coefficient b u m l hd href hr he hm 0]
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,← smul_sub]
  congr 1
  simp only [rightCoefficient,rightForm,coefficientWord,
    Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,
    Matrix.mul_smul,Matrix.smul_mul,mul_one,smul_add,smul_sub,mul_assoc]
  module

theorem secondPair_normalized (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (l m : K) (hd : (D b.physical 1).det≠0) (href : (Lrow b 1).det≠0)
    (hr : b.r≠0) (he : EtaDivisionData.etaDen b.physical≠0)
    (hl : (shift (X b) l).det≠0) (hm : (shift (X b) m).det≠0)
    (h k : Fin 2) :
    resolvedNumerator b m l h*
        ((padj (Gfull b l)*Lfull b l)*R b.physical (ActualNumerators.oddIndex k))=
      (pg b l*pg b m) •
        (inv (shift (X b) m)*CrossComplement.fixedV b l h*weightedForm b*
          (normalizedOdd b k).transpose*(inv (shift (X b) l)).transpose*
          Om b.physical*R b.physical 1) := by
  have hdelta := ActualDonorUnits.delta_of_reference b.physical u.physical hd
  have hVX := (CrossComplement.fixedV_commute b u.physical hdelta l h).symm
  have hVQ : Commute (CrossComplement.fixedV b l h) (Q b) := by
    rw [Q,cache_eq]
    exact ((hVX.mul_right hVX).sub_right
      (DonorCompatibility.commute_smul _ _ _ hVX)).sub_right
      (DonorCompatibility.commute_smul _ _ _ (DonorCompatibility.commute_one _))
  rw [resolved_normalized b u m l hd href hr he hm h,
    middle_receiver b u.physical l hd href hl k]
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [mul_comm (pg b m) (pg b l)]
  congr 1
  calc
    _ = inv (shift (X b) m)*(Q b*CrossComplement.fixedV b l h)*
        D b.physical 1*inv (R b.physical 1)*inv (Om b.physical)*
        (normalizedOdd b k).transpose*(inv (shift (X b) l)).transpose*
        Om b.physical*R b.physical 1 := by noncomm_ring
    _ = _ := by rw [← hVQ.eq,weightedForm]; noncomm_ring

theorem secondHalf_normalized (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (l m : K) (hd : (D b.physical 1).det≠0) (href : (Lrow b 1).det≠0)
    (hr : b.r≠0) (he : EtaDivisionData.etaDen b.physical≠0)
    (hl : (shift (X b) l).det≠0) (hm : (shift (X b) m).det≠0) :
    secondHalf b l m=(pg b l*pg b m) •
      (inv (shift (X b) m)*leftCoefficient b l*
        (inv (shift (X b) l)).transpose*Om b.physical*R b.physical 1) := by
  rw [secondHalf,secondPair_normalized b u l m hd href hr he hl hm 0 1,
    secondPair_normalized b u l m hd href hr he hl hm 1 0,← smul_sub]
  congr 1
  rw [fixedV_expansion,fixedV_expansion]
  simp only [leftCoefficient,leftForm,Matrix.add_mul,Matrix.sub_mul,
    Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,Matrix.smul_mul,
    smul_add,smul_sub,mul_assoc]
  module

theorem rightCoefficient_block_factor (b : GraphBase K)
    (u : GraphReflection.GraphOpen b) (l : K)
    (hd : (D b.physical 1).det≠0) (href : (Lrow b 1).det≠0)
    (hr : b.r≠0) (he : EtaDivisionData.etaDen b.physical≠0)
    (v : Fin 4 → K)
    (hv : IsUnit (CyclicAlternatingForms.cyclic (block (X b) 0) v)) :
    block (rightCoefficient b l) 0=
      (block (X b) 0+l • (1 : M4 (K:=K))).transpose*
        lowerAlternating b*block (Q b) 0 := by
  have hO : (block (Om b.physical) 1).transpose= -block (Om b.physical) 1 := by
    rw [← block_transpose,PhysicalReference.omega_skew] <;> rfl
  have h := DonorTracefreeContractions.lower_quadratic_factor b u hd href hr he
    v hv (block (Om b.physical) 1) hO l
  dsimp only at h
  rw [← DonorTracefreeContractions.block_quadratic b hd] at h
  rw [rightCoefficient,block_add,
    block_mul_even_right _ _ (even_sub (even_smul l (even_X b hd))
      (even_smul b.A even_one)),
    block_mul_even_right _ _ (even_sub (even_smul (l+cg b.physical) even_one)
      (even_X b hd)),rightForm_block b hd,rightForm_block b hd]
  simpa only [block_sub,block_smul,block_one,lowerAlternating] using h

theorem leftCoefficient_block_factor (b : GraphBase K)
    (u : GraphReflection.GraphOpen b) (l : K)
    (hd : (D b.physical 1).det≠0) (href : (Lrow b 1).det≠0)
    (hr : b.r≠0) (he : EtaDivisionData.etaDen b.physical≠0)
    (v : Fin 4 → K)
    (hv : IsUnit (CyclicAlternatingForms.cyclic (block (X b) 0) v)) :
    block (leftCoefficient b l) 0=
      upperAlternating b*(block (X b) 0+l • (1 : M4 (K:=K))).transpose := by
  have h := DonorTracefreeContractions.upper_shift_factor b u hd href hr he v hv
    (block (weightedForm b) 1)
    (weightedForm_block_skew b u.physical hd href (ActualRulingRatio.cgDen_ne b u) 1) l
  dsimp only at h
  rw [leftCoefficient,block_add,block_sub,block_smul,
    block_mul _ _ (even_X b hd),
    leftForm_block b hd _ (weightedForm_even b hd href),
    leftForm_block b hd _ (weightedForm_even b hd href),
    leftForm_block b hd _ (weightedForm_even b hd href)]
  simpa only [upperAlternating] using h

theorem firstHalf_block (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (l m : K) (hd : (D b.physical 1).det≠0) (href : (Lrow b 1).det≠0)
    (hr : b.r≠0) (he : EtaDivisionData.etaDen b.physical≠0)
    (hl : (shift (X b) l).det≠0) (hm : (shift (X b) m).det≠0)
    (v : Fin 4 → K)
    (hv : IsUnit (CyclicAlternatingForms.cyclic (block (X b) 0) v)) :
    block (firstHalf b l m) 0=(pg b l*pg b m) •
      (block (inv (Om b.physical)) 0*lowerAlternating b*block (Q b) 0*
        block (inv (shift (X b) m)) 0*block (D b.physical 1) 0) := by
  have hOi := even_inv (omega_even b.physical) (reference_units b href).2
  have hIl := even_inv (shift_even b hd l) hl
  have hIm := even_inv (shift_even b hd m) hm
  rw [firstHalf_normalized b u l m hd href hr he hl hm,block_smul]
  congr 1
  rw [block_mul_even_right _ _ (donor_even b.physical 1 (by decide)),
    block_mul_even_right _ _ hIm,
    block_mul _ _ (even_mul hOi (even_transpose hIl)),
    block_mul _ _ hOi,block_transpose,
    rightCoefficient_block_factor b u l hd href hr he v hv]
  calc
    _ = block (inv (Om b.physical)) 0*
        ((block (inv (shift (X b) l)) 0).transpose*
          (block (X b) 0+l • (1 : M4 (K:=K))).transpose)*
        lowerAlternating b*block (Q b) 0*
        block (inv (shift (X b) m)) 0*block (D b.physical 1) 0 := by noncomm_ring
    _ = _ := by
      rw [← Matrix.transpose_mul,inverse_shift_block_right b l hd hl 0,
        Matrix.transpose_one,mul_one]

theorem secondHalf_block (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (l m : K) (hd : (D b.physical 1).det≠0) (href : (Lrow b 1).det≠0)
    (hr : b.r≠0) (he : EtaDivisionData.etaDen b.physical≠0)
    (hl : (shift (X b) l).det≠0) (hm : (shift (X b) m).det≠0)
    (v : Fin 4 → K)
    (hv : IsUnit (CyclicAlternatingForms.cyclic (block (X b) 0) v)) :
    block (secondHalf b l m) 0=(pg b l*pg b m) •
      (block (inv (shift (X b) m)) 0*upperAlternating b*
        block (Om b.physical) 0*block (R b.physical 1) 0) := by
  have hIl := even_inv (shift_even b hd l) hl
  have hIm := even_inv (shift_even b hd m) hm
  rw [secondHalf_normalized b u l m hd href hr he hl hm,block_smul]
  congr 1
  rw [block_mul_even_right _ _ (receiver_even b.physical 1 (by decide)),
    block_mul_even_right _ _ (omega_even b.physical),
    block_mul_even_right _ _ (even_transpose hIl),
    block_mul _ _ hIm,block_transpose,
    leftCoefficient_block_factor b u l hd href hr he v hv]
  calc
    _ = block (inv (shift (X b) m)) 0*upperAlternating b*
        ((block (X b) 0+l • (1 : M4 (K:=K))).transpose*
          (block (inv (shift (X b) l)) 0).transpose)*
        block (Om b.physical) 0*block (R b.physical 1) 0 := by noncomm_ring
    _ = _ := by
      rw [← Matrix.transpose_mul,inverse_shift_block_left b l hd hl 0,
        Matrix.transpose_one,mul_one]

def companionWord (b : GraphBase K) (m : K) : M4 (K:=K) :=
  pg b m •
    (block (inv (Om b.physical)) 0*lowerAlternating b*block (Q b) 0*
        block (inv (shift (X b) m)) 0*block (D b.physical 1) 0+
      block (inv (shift (X b) m)) 0*upperAlternating b*
        block (Om b.physical) 0*block (R b.physical 1) 0)

/-- The first reference occurs only in its original Gram Pfaffian.
The remaining word uses the companion reference and the same source. -/
theorem companion_polar_factor (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (l m : K) (hd : (D b.physical 1).det≠0) (href : (Lrow b 1).det≠0)
    (hr : b.r≠0) (he : EtaDivisionData.etaDen b.physical≠0)
    (hl : (shift (X b) l).det≠0) (hm : (shift (X b) m).det≠0)
    (v : Fin 4 → K)
    (hv : IsUnit (CyclicAlternatingForms.cyclic (block (X b) 0) v)) :
    block (polar (padj (Gfull b l)*Lfull b l)
      (receiverPart (EtaArchive.actualSource b)) (resolvedNumerator b m l)) 0=
      pg b l • companionWord b m := by
  have hp : polar (padj (Gfull b l)*Lfull b l)
      (receiverPart (EtaArchive.actualSource b)) (resolvedNumerator b m l)=
      firstHalf b l m+secondHalf b l m := by
    have hR (h : Fin 2) : receiverPart (EtaArchive.actualSource b) h=
        R b.physical (ActualNumerators.oddIndex h) := rfl
    simp only [polar,bracket,hR,firstHalf,secondHalf]
    noncomm_ring
  rw [hp,block_add,firstHalf_block b u l m hd href hr he hl hm v hv,
    secondHalf_block b u l m hd href hr he hl hm v hv]
  simp only [companionWord,smul_add,smul_smul]

theorem companionWord_diagonal (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (m : K) (hd : (D b.physical 1).det≠0) (href : (Lrow b 1).det≠0)
    (hr : b.r≠0) (he : EtaDivisionData.etaDen b.physical≠0)
    (hm : (shift (X b) m).det≠0) (v : Fin 4 → K)
    (hv : IsUnit (CyclicAlternatingForms.cyclic (block (X b) 0) v)) :
    companionWord b m=
      block (polarWord b m m (receiverPart (EtaArchive.actualSource b))) 0 := by
  have hL : (Lfull b m).det≠0 := by
    rw [Lfull,PhysicalReference.reference_linear b u.physical hd m,Matrix.det_mul]
    exact mul_ne_zero href hm
  have hp : pg b m≠0 := pfG_ne b m
    (receiving_shift_unit b u.physical m hd href hm) hL 0
  have h1 := companion_polar_factor b u m m hd href hr he hm hm v hv
  have h2 := congrArg (fun M : M8 (K:=K) => block M 0)
    (same_reference_polar b u m m (receiverPart (EtaArchive.actualSource b))
      hd href hr he hm)
  rw [block_smul] at h2
  have h := congrArg (fun M : M4 (K:=K) => (pg b m)⁻¹ • M) (h1.symm.trans h2)
  simpa only [smul_smul,inv_mul_cancel₀ hp,one_smul] using h

/-- The original companion polar equals the same-reference quotient
at the companion. No additional scalar relation is assumed. -/
theorem companion_polar (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (l m : K) (hd : (D b.physical 1).det≠0) (href : (Lrow b 1).det≠0)
    (hr : b.r≠0) (he : EtaDivisionData.etaDen b.physical≠0)
    (hl : (shift (X b) l).det≠0) (hm : (shift (X b) m).det≠0)
    (v : Fin 4 → K)
    (hv : IsUnit (CyclicAlternatingForms.cyclic (block (X b) 0) v)) :
    block (polar (padj (Gfull b l)*Lfull b l)
      (receiverPart (EtaArchive.actualSource b)) (resolvedNumerator b m l)) 0=
      pg b l •
        block (polarWord b m m (receiverPart (EtaArchive.actualSource b))) 0 := by
  rw [companion_polar_factor b u l m hd href hr he hl hm v hv,
    companionWord_diagonal b u m hd href hr he hm v hv]

end
end Brent.Paper2.Nonlinear.Receiving.CompanionPolarReduction
