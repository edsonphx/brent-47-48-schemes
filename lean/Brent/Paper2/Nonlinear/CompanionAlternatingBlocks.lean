import Brent.Paper2.Nonlinear.TangentReferenceNormalization
import Brent.Paper2.Nonlinear.DonorTracefreeContractions

/-! Alternating blocks in the original companion polar. The lower and
upper odd donor blocks use the same original first even operator.
The weighted form is a congruence of the original weighted source,
so its skewness requires no inverse of that source or of Q. -/
namespace Brent.Paper2.Nonlinear.Receiving.CompanionAlternatingBlocks

open PhysicalSource CubicBalance SourceAffineBinding
open ActualAffineInverse ActualOddRulingDegree ActualDonorDivision
open ActualDonorCancellation DonorDivisionActualCoefficients
open TangentReferenceNormalization
open PhysicalReference (weightedZ)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem blockAt_mul_even_right (A B : M8 (K:=K)) (hB : even B) (g h : Fin 2) :
    blockAt (A*B) g h=blockAt A g h*block B h := by
  change blockAt (A*B) g h=blockAt A g h*blockAt B h h
  rw [blockAt_mul]
  fin_cases h
  · rw [off_zero B hB 1 0 (by decide),mul_zero,add_zero]
  · rw [off_zero B hB 0 1 (by decide),mul_zero,zero_add]

theorem block_mul_even_right (A B : M8 (K:=K)) (hB : even B) (g : Fin 2) :
    block (A*B) g=block A g*block B g :=
  blockAt_mul_even_right A B hB g g

theorem blockAt_transpose (A : M8 (K:=K)) (g h : Fin 2) :
    blockAt A.transpose g h=(blockAt A h g).transpose := rfl

theorem normalizedOdd_diagonal (b : GraphBase K)
    (hd : (D b.physical 1).det≠0) (h g : Fin 2) :
    blockAt (normalizedOdd b h) g g=0 := by
  have hz : blockAt (D b.physical (ActualNumerators.oddIndex h)) g g=0 := by
    ext i j
    fin_cases h <;> fin_cases g <;> fin_cases i <;> fin_cases j <;> rfl
  rw [normalizedOdd,blockAt_mul_even_right _ _
    (even_inv (donor_even _ 1 (by decide)) hd),hz,zero_mul]

theorem lower_contraction_block (A O B : M8 (K:=K))
    (hA : blockAt A 0 0=0) (hO : even O) :
    block (A.transpose*O*B) 0=
      (blockAt A 1 0).transpose*block O 1*blockAt B 1 0 := by
  change blockAt ((A.transpose*O)*B) 0 0=_
  rw [blockAt_mul,blockAt_mul_even_right _ _ hO,
    blockAt_mul_even_right _ _ hO,blockAt_transpose,blockAt_transpose,hA,
    Matrix.transpose_zero,zero_mul,zero_mul,zero_add]

theorem upper_contraction_block (A O B : M8 (K:=K))
    (hB : blockAt B 0 0=0) (hO : even O) :
    block (A*O*B.transpose) 0=
      blockAt A 0 1*block O 1*(blockAt B 0 1).transpose := by
  change blockAt ((A*O)*B.transpose) 0 0=_
  rw [blockAt_mul,blockAt_transpose,blockAt_transpose,hB,
    Matrix.transpose_zero,mul_zero,zero_add,blockAt_mul_even_right _ _ hO]

def rightForm (b : GraphBase K) (T : M2 (K:=K)) : M8 (K:=K) :=
  (normalizedOdd b 0).transpose*Om b.physical*normalizedMix b T 1-
    (normalizedOdd b 1).transpose*Om b.physical*normalizedMix b T 0

def leftForm (b : GraphBase K) (O : M8 (K:=K)) (T : M2 (K:=K)) : M8 (K:=K) :=
  normalizedMix b T 0*O*(normalizedOdd b 1).transpose-
    normalizedMix b T 1*O*(normalizedOdd b 0).transpose

theorem rightForm_block (b : GraphBase K) (hd : (D b.physical 1).det≠0)
    (T : M2 (K:=K)) :
    block (rightForm b T) 0=
      TracefreeQuadraticDivision.rightForm (block (Om b.physical) 1)
        (DonorTracefreeContractions.lowerPair b) T := by
  rw [rightForm,block_sub,
    lower_contraction_block _ _ _ (normalizedOdd_diagonal b hd 0 0) (omega_even _),
    lower_contraction_block _ _ _ (normalizedOdd_diagonal b hd 1 0) (omega_even _)]
  change (DonorTracefreeContractions.lowerPair b 0).transpose*
      block (Om b.physical) 1*blockAt (fullMix b T 1*inv (D b.physical 1)) 1 0-
    (DonorTracefreeContractions.lowerPair b 1).transpose*
      block (Om b.physical) 1*blockAt (fullMix b T 0*inv (D b.physical 1)) 1 0=_
  rw [DonorTracefreeContractions.lower_mix,DonorTracefreeContractions.lower_mix]
  rfl

theorem leftForm_block (b : GraphBase K) (hd : (D b.physical 1).det≠0)
    (O : M8 (K:=K)) (hO : even O) (T : M2 (K:=K)) :
    block (leftForm b O T) 0=
      TracefreeQuadraticDivision.leftForm (block O 1)
        (DonorTracefreeContractions.upperPair b) T := by
  rw [leftForm,block_sub,
    upper_contraction_block _ _ _ (normalizedOdd_diagonal b hd 1 0) hO,
    upper_contraction_block _ _ _ (normalizedOdd_diagonal b hd 0 0) hO]
  change blockAt (fullMix b T 0*inv (D b.physical 1)) 0 1*block O 1*
      (DonorTracefreeContractions.upperPair b 1).transpose-
    blockAt (fullMix b T 1*inv (D b.physical 1)) 0 1*block O 1*
      (DonorTracefreeContractions.upperPair b 0).transpose=_
  rw [DonorTracefreeContractions.upper_mix,DonorTracefreeContractions.upper_mix]
  rfl

def weightedForm (b : GraphBase K) : M8 (K:=K) :=
  Q b*D b.physical 1*inv (R b.physical 1)*inv (Om b.physical)

theorem weightedForm_even (b : GraphBase K) (hd : (D b.physical 1).det≠0)
    (href : (Lrow b 1).det≠0) : even (weightedForm b) := by
  obtain ⟨hR,hO⟩ := reference_units b href
  exact even_mul
    (even_mul (even_mul (even_Q b hd) (donor_even _ 1 (by decide)))
      (even_inv (receiver_even _ 1 (by decide)) hR))
    (even_inv (omega_even _) hO)

/-- The sign comes from Lrow_1=-(Omega*R_1)^t. -/
theorem weightedForm_congruence (b : GraphBase K) (href : (Lrow b 1).det≠0) :
    weightedForm b=
      -((inv (R b.physical 1)*inv (Om b.physical)).transpose*
        weightedZ b*(inv (R b.physical 1)*inv (Om b.physical))) := by
  obtain ⟨hR,hO⟩ := reference_units b href
  let P := inv (R b.physical 1)*inv (Om b.physical)
  have hP : (Om b.physical*R b.physical 1)*P=1 := by
    dsimp only [P]
    calc
      _ = Om b.physical*(R b.physical 1*inv (R b.physical 1))*
          inv (Om b.physical) := by noncomm_ring
      _ = 1 := by rw [inv_right _ hR,mul_one,inv_right _ hO]
  have hL : Lrow b 1= -(Om b.physical*R b.physical 1).transpose := by
    simp only [Lrow,Matrix.transpose_mul,PhysicalReference.omega_skew,mul_neg,neg_neg]
  have hPL : P.transpose*Lrow b 1= -(1 : M8 (K:=K)) := by
    rw [hL,Matrix.mul_neg,← Matrix.transpose_mul,hP,Matrix.transpose_one]
  have hW : weightedZ b=Lrow b 1*Q b*D b.physical 1 := by
    rw [weightedZ,cache_eq] <;> rfl
  change weightedForm b= -(P.transpose*weightedZ b*P)
  calc
    _ = Q b*D b.physical 1*P := by simp only [weightedForm,P,mul_assoc]
    _ = -((P.transpose*Lrow b 1)*Q b*D b.physical 1*P) := by
      rw [hPL,neg_mul,one_mul,neg_mul,neg_mul,neg_neg]
    _ = _ := by rw [hW]; noncomm_ring

theorem weightedForm_block_skew (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (href : (Lrow b 1).det≠0)
    (hc : cgDen b.physical≠0) (g : Fin 2) :
    (block (weightedForm b) g).transpose= -block (weightedForm b) g := by
  obtain ⟨hR,hO⟩ := reference_units b href
  let P := inv (R b.physical 1)*inv (Om b.physical)
  have hP : even P := even_mul (even_inv (receiver_even _ 1 (by decide)) hR)
    (even_inv (omega_even _) hO)
  have hW : even (weightedZ b) := Z_even b u hd
  have hb : block (weightedForm b) g=
      -((block P g).transpose*block (weightedZ b) g*block P g) := by
    rw [weightedForm_congruence b href]
    change -(block (P.transpose*weightedZ b*P) g)=_
    rw [block_mul _ _ (even_mul (even_transpose hP) hW),
      block_mul _ _ (even_transpose hP),block_transpose]
  rw [hb,Matrix.transpose_neg,Matrix.transpose_mul,Matrix.transpose_mul,
    Matrix.transpose_transpose,PhysicalTangentSandwich.weighted_block_skew b u hd hc]
  noncomm_ring

theorem shift_even (b : GraphBase K) (hd : (D b.physical 1).det≠0) (x : K) :
    even (shift (X b) x) :=
  even_add (even_X b hd) (even_smul x even_one)

theorem shift_block (b : GraphBase K) (x : K) (g : Fin 2) :
    block (shift (X b) x) g=block (X b) g+x • (1 : M4 (K:=K)) := by
  rw [shift,block_add,block_smul,block_one]

theorem inverse_shift_block_left (b : GraphBase K) (x : K)
    (hd : (D b.physical 1).det≠0) (hx : (shift (X b) x).det≠0) (g : Fin 2) :
    block (inv (shift (X b) x)) g*(block (X b) g+x • (1 : M4 (K:=K)))=1 := by
  rw [← shift_block]
  exact block_left_inv _ (shift_even b hd x) hx g

theorem inverse_shift_block_right (b : GraphBase K) (x : K)
    (hd : (D b.physical 1).det≠0) (hx : (shift (X b) x).det≠0) (g : Fin 2) :
    (block (X b) g+x • (1 : M4 (K:=K)))*block (inv (shift (X b) x)) g=1 := by
  rw [← shift_block]
  exact block_right_inv _ (shift_even b hd x) hx g

end
end Brent.Paper2.Nonlinear.Receiving.CompanionAlternatingBlocks
