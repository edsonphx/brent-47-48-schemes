import Brent.Paper2.Nonlinear.TangentPolarReduction
import Brent.Paper2.Nonlinear.NormalizedPairing

/-! Normal forms for the original tangent reference and its companion.
All inverses are the existing certified inverses. The fixed receiving
and alternating units follow from the retained Lrow reference unit;
the varying receiving unit follows from the original donor shift. -/
namespace Brent.Paper2.Nonlinear.Receiving.TangentReferenceNormalization

open PhysicalSource CubicBalance SourceAffineBinding
open ActualAffineInverse ActualOddRulingDegree ActualDonorDivision
open ActualDonorCancellation DonorDivisionActualCoefficients
open PhysicalReference (refR)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def normalizedOdd (b : GraphBase K) (h : Fin 2) : M8 (K:=K) :=
  D b.physical (ActualNumerators.oddIndex h)*inv (D b.physical 1)

def normalizedMix (b : GraphBase K) (T : M2 (K:=K)) (h : Fin 2) : M8 (K:=K) :=
  fullMix b T h*inv (D b.physical 1)

theorem normalizedMix_eq (b : GraphBase K) (T : M2 (K:=K)) (h : Fin 2) :
    normalizedMix b T h=T h 0 • normalizedOdd b 0+T h 1 • normalizedOdd b 1 := by
  simp [normalizedMix,normalizedOdd,fullMix,ActualNumerators.oddIndex,
    Matrix.add_mul,Matrix.smul_mul]

theorem normalizedOdd_commute (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (h : Fin 2) :
    Commute (normalizedOdd b h) (X b) := by
  have hdelta := ActualDonorUnits.delta_of_reference b.physical u hd
  fin_cases h
  · simpa [normalizedOdd,ActualNumerators.oddIndex,X,cache_eq] using
      (DonorAlgebra.physical_commutes b.physical u hdelta 0 2).symm
  · simpa [normalizedOdd,ActualNumerators.oddIndex,X,cache_eq] using
      (DonorAlgebra.physical_commutes b.physical u hdelta 0 3).symm

theorem inverse_shift_commute (b : GraphBase K) (x : K) (N : M8 (K:=K))
    (hx : (shift (X b) x).det≠0) (hN : Commute N (X b)) :
    Commute N (inv (shift (X b) x)) := by
  apply DonorCompatibility.commute_inverse _ _ hx
  rw [shift]
  exact hN.add_right
    (DonorCompatibility.commute_smul _ _ _ (DonorCompatibility.commute_one _))

theorem reference_units (b : GraphBase K) (href : (Lrow b 1).det≠0) :
    (R b.physical 1).det≠0 ∧ (Om b.physical).det≠0 := by
  simpa only [Lrow,Matrix.det_mul,Matrix.det_transpose,mul_ne_zero_iff] using href

theorem receiving_shift_unit (b : GraphBase K) (u : UnitOpen b.physical)
    (x : K) (hd : (D b.physical 1).det≠0) (href : (Lrow b 1).det≠0)
    (hx : (shift (X b) x).det≠0) : (refR b x).det≠0 := by
  have hL : ((refR b x).transpose*Om b.physical).det≠0 := by
    rw [PhysicalReference.reference_linear b u hd x,Matrix.det_mul]
    exact mul_ne_zero href hx
  exact (mul_ne_zero_iff.mp
    (by simpa only [Matrix.det_mul,Matrix.det_transpose] using hL)).1

theorem reference_inverse_normalized (b : GraphBase K) (u : UnitOpen b.physical)
    (x : K) (hd : (D b.physical 1).det≠0) (href : (Lrow b 1).det≠0)
    (hx : (shift (X b) x).det≠0) :
    inv (refR b x)=inv (R b.physical 1)*inv (Om b.physical)*
      (inv (shift (X b) x)).transpose*Om b.physical := by
  obtain ⟨hR,hO⟩ := reference_units b href
  have ht : Om b.physical*refR b x=
      (shift (X b) x).transpose*Om b.physical*R b.physical 1 := by
    have h := congrArg Matrix.transpose (PhysicalReference.reference_linear b u hd x)
    simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,
      PhysicalReference.omega_skew,neg_mul,mul_neg,neg_inj,mul_assoc] using h
  apply inv_of_left
  calc
    _ = inv (R b.physical 1)*inv (Om b.physical)*
        (inv (shift (X b) x)).transpose*(Om b.physical*refR b x) := by
      noncomm_ring
    _ = inv (R b.physical 1)*inv (Om b.physical)*
        ((inv (shift (X b) x)).transpose*(shift (X b) x).transpose)*
        Om b.physical*R b.physical 1 := by rw [ht]; noncomm_ring
    _ = inv (R b.physical 1)*(inv (Om b.physical)*Om b.physical)*
        R b.physical 1 := by
      rw [← Matrix.transpose_mul,inv_right _ hx,Matrix.transpose_one]
      noncomm_ring
    _ = 1 := by rw [inv_left _ hO,mul_one,inv_left _ hR]

theorem receiver_normalized (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (href : (Lrow b 1).det≠0) (h : Fin 2) :
    R b.physical (ActualNumerators.oddIndex h)=
      inv (Om b.physical)*(normalizedOdd b h).transpose*Om b.physical*
        R b.physical 1 := by
  obtain ⟨hR,hO⟩ := reference_units b href
  have hpair := NormalizedPairing.all_normalized b.physical u
    (inv (D b.physical 1)) (inv (R b.physical 1)) (inv (Om b.physical))
    (inv_right _ hd) (inv_right _ hR) (inv_left _ hO) (ActualNumerators.oddIndex h)
  have hp := congrArg (fun M : M8 (K:=K) => M*R b.physical 1) hpair
  simpa only [normalizedOdd,mul_assoc,inv_left _ hR,mul_one] using hp

theorem middle_normalized (b : GraphBase K) (u : UnitOpen b.physical)
    (x : K) (hd : (D b.physical 1).det≠0) (href : (Lrow b 1).det≠0)
    (hx : (shift (X b) x).det≠0) :
    padj (Gfull b x)*Lfull b x=
      pg b x • (inv (R b.physical 1)*inv (Om b.physical)*
        (inv (shift (X b) x)).transpose*Om b.physical) := by
  rw [← full_J0 b u x (receiving_shift_unit b u x hd href hx)]
  change pg b x • inv (refR b x)=_
  rw [reference_inverse_normalized b u x hd href hx]

theorem receiver_middle (b : GraphBase K) (u : UnitOpen b.physical)
    (x : K) (hd : (D b.physical 1).det≠0) (href : (Lrow b 1).det≠0)
    (hx : (shift (X b) x).det≠0) (h : Fin 2) :
    R b.physical (ActualNumerators.oddIndex h)*(padj (Gfull b x)*Lfull b x)=
      pg b x • (inv (Om b.physical)*(inv (shift (X b) x)).transpose*
        (normalizedOdd b h).transpose*Om b.physical) := by
  obtain ⟨hR,hO⟩ := reference_units b href
  have hn := inverse_shift_commute b x (normalizedOdd b h) hx
    (normalizedOdd_commute b u hd h)
  have ht : (normalizedOdd b h).transpose*(inv (shift (X b) x)).transpose=
      (inv (shift (X b) x)).transpose*(normalizedOdd b h).transpose := by
    simpa only [Matrix.transpose_mul] using congrArg Matrix.transpose hn.eq.symm
  rw [receiver_normalized b u hd href h,middle_normalized b u x hd href hx,
    Matrix.mul_smul]
  congr 1
  calc
    _ = inv (Om b.physical)*(normalizedOdd b h).transpose*
        (Om b.physical*(R b.physical 1*inv (R b.physical 1))*inv (Om b.physical))*
        (inv (shift (X b) x)).transpose*Om b.physical := by noncomm_ring
    _ = inv (Om b.physical)*
        ((normalizedOdd b h).transpose*(inv (shift (X b) x)).transpose)*
        Om b.physical := by rw [inv_right _ hR,mul_one,inv_right _ hO]; noncomm_ring
    _ = _ := by rw [ht]; noncomm_ring

theorem middle_receiver (b : GraphBase K) (u : UnitOpen b.physical)
    (x : K) (hd : (D b.physical 1).det≠0) (href : (Lrow b 1).det≠0)
    (hx : (shift (X b) x).det≠0) (h : Fin 2) :
    (padj (Gfull b x)*Lfull b x)*R b.physical (ActualNumerators.oddIndex h)=
      pg b x • (inv (R b.physical 1)*inv (Om b.physical)*
        (normalizedOdd b h).transpose*(inv (shift (X b) x)).transpose*
        Om b.physical*R b.physical 1) := by
  obtain ⟨hR,hO⟩ := reference_units b href
  have hn := inverse_shift_commute b x (normalizedOdd b h) hx
    (normalizedOdd_commute b u hd h)
  have ht : (inv (shift (X b) x)).transpose*(normalizedOdd b h).transpose=
      (normalizedOdd b h).transpose*(inv (shift (X b) x)).transpose := by
    simpa only [Matrix.transpose_mul] using congrArg Matrix.transpose hn.eq
  rw [middle_normalized b u x hd href hx,receiver_normalized b u hd href h,
    Matrix.smul_mul]
  congr 1
  calc
    _ = inv (R b.physical 1)*inv (Om b.physical)*
        (inv (shift (X b) x)).transpose*(Om b.physical*inv (Om b.physical))*
        (normalizedOdd b h).transpose*Om b.physical*R b.physical 1 := by noncomm_ring
    _ = inv (R b.physical 1)*inv (Om b.physical)*
        ((inv (shift (X b) x)).transpose*(normalizedOdd b h).transpose)*
        Om b.physical*R b.physical 1 := by rw [inv_right _ hO]; noncomm_ring
    _ = _ := by rw [ht]; noncomm_ring

def coefficientWord (b : GraphBase K) (y : K) (h : Fin 2) : M8 (K:=K) :=
  normalizedMix b (boundaryMatrix b 0) h*(y • X b-b.A • (1 : M8 (K:=K)))+
    normalizedMix b (boundaryMatrix b 2) h*
      ((y+cg b.physical) • (1 : M8 (K:=K))-X b)

theorem coefficientWord_binding (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (y : K) (hd : (D b.physical 1).det≠0) (href : (Lrow b 1).det≠0)
    (hr : b.r≠0) (he : EtaDivisionData.etaDen b.physical≠0) (h : Fin 2) :
    Q b*CrossComplement.fixedV b y h=coefficientWord b y h := by
  have hdelta := ActualDonorUnits.delta_of_reference b.physical u.physical hd
  have hA := CrossComplement.fullMix_norm_commute b u.physical hdelta
    (boundaryMatrix b 0) h
  have hC := CrossComplement.fullMix_norm_commute b u.physical hdelta
    (boundaryMatrix b 2) h
  calc
    _ = X b*(y • normalizedMix b (boundaryMatrix b 0) h-
        normalizedMix b (boundaryMatrix b 2) h)+
        (y+cg b.physical) • normalizedMix b (boundaryMatrix b 2) h-
        b.A • normalizedMix b (boundaryMatrix b 0) h := by
      rw [CrossComplement.fixedV,← mul_assoc,Q_V b u hd href hr he]
      simp only [normalizedMix,Ba,Bc,Matrix.add_mul,Matrix.sub_mul,
        Matrix.smul_mul,mul_assoc]
    _ = _ := by
      simp only [coefficientWord,normalizedMix,Matrix.mul_sub,Matrix.mul_smul,
        mul_one,hA.eq,hC.eq]
      module

theorem resolved_normalized (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (x y : K) (hd : (D b.physical 1).det≠0) (href : (Lrow b 1).det≠0)
    (hr : b.r≠0) (he : EtaDivisionData.etaDen b.physical≠0)
    (hx : (shift (X b) x).det≠0) (h : Fin 2) :
    TangentPolynomialCertificate.resolvedNumerator b x y h=
      pg b x • (inv (shift (X b) x)*Q b*CrossComplement.fixedV b y h*
        D b.physical 1) := by
  have hV : CrossComplement.fixedV b y h*D b.physical 1=V b y h := by
    rw [CrossComplement.fixedV,mul_assoc,inv_left _ hd,mul_one]
  rw [TangentPolynomialCertificate.resolvedNumerator,
    TangentPolarReduction.donorCoefficient_factor b u y h hd href hr he]
  calc
    _ = ((refR b x*padj (Gfull b x))*Lrow b 1)*Q b*V b y h := by noncomm_ring
    _ = _ := by
      rw [PhysicalReferencePolynomialProduct.reference_resolvent b u.physical x hd hx,
        ← hV]
      simp only [Matrix.smul_mul,mul_assoc]

theorem resolved_coefficient (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (x y : K) (hd : (D b.physical 1).det≠0) (href : (Lrow b 1).det≠0)
    (hr : b.r≠0) (he : EtaDivisionData.etaDen b.physical≠0)
    (hx : (shift (X b) x).det≠0) (h : Fin 2) :
    TangentPolynomialCertificate.resolvedNumerator b x y h=
      pg b x • (coefficientWord b y h*inv (shift (X b) x)*D b.physical 1) := by
  have hdelta := ActualDonorUnits.delta_of_reference b.physical u.physical hd
  have hV : Commute (CrossComplement.fixedV b y h) (X b) :=
    (CrossComplement.fixedV_commute b u.physical hdelta y h).symm
  have hQ : Commute (Q b) (X b) := Q_X_commute b
  have hn := inverse_shift_commute b x (Q b*CrossComplement.fixedV b y h) hx
    (hQ.mul_left hV)
  rw [resolved_normalized b u x y hd href hr he hx h]
  congr 1
  calc
    _ = (inv (shift (X b) x)*(Q b*CrossComplement.fixedV b y h))*
        D b.physical 1 := by noncomm_ring
    _ = _ := by rw [← hn.eq,coefficientWord_binding b u y hd href hr he h]

end
end Brent.Paper2.Nonlinear.Receiving.TangentReferenceNormalization
