import Brent.Paper2.Nonlinear.NormalizedDonorQuotient
import Brent.Paper2.Nonlinear.TracefreeQuadraticDivision

/-! Alternating contraction factors for the original tracefree donor
division matrices. Every quotient is the existing physical quotient,
and the first donor block is the original normalized operator. -/
namespace Brent.Paper2.Nonlinear.Receiving.DonorTracefreeContractions

open PhysicalSource CubicBalance ActualDonorDivision ActualDonorCancellation
open DonorDivisionActualCoefficients
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def upperPair (b : GraphBase K) (h : Fin 2) : M4 (K:=K) :=
  blockAt (D b.physical (ActualNumerators.oddIndex h)*inv (D b.physical 1)) 0 1

def lowerPair (b : GraphBase K) (h : Fin 2) : M4 (K:=K) :=
  blockAt (D b.physical (ActualNumerators.oddIndex h)*inv (D b.physical 1)) 1 0

theorem upper_mix (b : GraphBase K) (T : M2 (K:=K)) (h : Fin 2) :
    blockAt (fullMix b T h*inv (D b.physical 1)) 0 1=
      TracefreeQuadraticDivision.mix (upperPair b) T h := by
  simp only [fullMix,Matrix.add_mul,Matrix.smul_mul] <;> rfl

theorem lower_mix (b : GraphBase K) (T : M2 (K:=K)) (h : Fin 2) :
    blockAt (fullMix b T h*inv (D b.physical 1)) 1 0=
      TracefreeQuadraticDivision.mix (lowerPair b) T h := by
  simp only [fullMix,Matrix.add_mul,Matrix.smul_mul] <;> rfl

private theorem normalized_even (b : GraphBase K) (hd : (D b.physical 1).det≠0) :
    even (X b) := by
  rw [X,cache_eq]
  exact even_mul (donor_even _ 0 (by decide))
    (even_inv (donor_even _ 1 (by decide)) hd)

private theorem quadratic_even (b : GraphBase K) (hd : (D b.physical 1).det≠0) :
    even (Q b) := by
  have hx := normalized_even b hd
  rw [Q,cache_eq]
  exact even_sub (even_sub (even_mul hx hx) (even_smul _ hx)) (even_smul _ even_one)

theorem block_quadratic (b : GraphBase K) (hd : (D b.physical 1).det≠0) :
    block (Q b) 0=TracefreeQuadraticDivision.quadratic
      (block (X b) 0) (cg b.physical) b.A := by
  rw [Q,cache_eq,block_sub,block_sub,block_mul _ _ (normalized_even b hd),
    block_smul,block_smul,block_one]
  rfl

/-- The lower odd blocks are right modules for the first even donor block. -/
theorem lower_division (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (hd : (D b.physical 1).det≠0) (href : (Lrow b 1).det≠0)
    (hr : b.r≠0) (he : EtaDivisionData.etaDen b.physical≠0) (h : Fin 2) :
    TracefreeQuadraticDivision.mix (lowerPair b) (etaMatrix b) h*
        TracefreeQuadraticDivision.quadratic (block (X b) 0) (cg b.physical) b.A=
      TracefreeQuadraticDivision.mix (lowerPair b) (boundaryMatrix b 0) h*
        block (X b) 0+
      TracefreeQuadraticDivision.mix (lowerPair b) (boundaryMatrix b 2) h := by
  have hdelta := ActualDonorUnits.delta_of_reference b.physical u.physical hd
  have hEX := (CrossComplement.fullMix_norm_commute b u.physical hdelta
    (etaMatrix b) h).symm
  have hEQ : Commute (fullMix b (etaMatrix b) h*inv (D b.physical 1)) (Q b) := by
    rw [Q,cache_eq]
    exact ((hEX.mul_right hEX).sub_right
      (DonorCompatibility.commute_smul _ _ _ hEX)).sub_right
      (DonorCompatibility.commute_smul _ _ _ (DonorCompatibility.commute_one _))
  have hAX := CrossComplement.fullMix_norm_commute b u.physical hdelta
    (boundaryMatrix b 0) h
  have hdiv := normalized_division b u hd href hr he h
  rw [← hEQ.eq,hAX.eq] at hdiv
  have hb := congrArg (fun M : M8 (K:=K) => blockAt M 1 0) hdiv
  have hp (A B : M8 (K:=K)) (hB : even B) :
      blockAt (A*B) 1 0=blockAt A 1 0*block B 0 := by
    change blockAt (A*B) 1 0=blockAt A 1 0*blockAt B 0 0
    rw [blockAt_mul,off_zero B hB 1 0 (by decide),mul_zero,add_zero]
  change blockAt ((fullMix b (etaMatrix b) h*inv (D b.physical 1))*Q b) 1 0=
    blockAt ((fullMix b (boundaryMatrix b 0) h*inv (D b.physical 1))*X b) 1 0+
      blockAt (fullMix b (boundaryMatrix b 2) h*inv (D b.physical 1)) 1 0 at hb
  rw [hp _ _ (quadratic_even b hd),hp _ _ (normalized_even b hd),
    lower_mix,lower_mix,lower_mix,block_quadratic b hd] at hb
  exact hb

/-- The upper odd blocks are left modules for the same first even block. -/
theorem upper_division (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (hd : (D b.physical 1).det≠0) (href : (Lrow b 1).det≠0)
    (hr : b.r≠0) (he : EtaDivisionData.etaDen b.physical≠0) (h : Fin 2) :
    TracefreeQuadraticDivision.quadratic (block (X b) 0) (cg b.physical) b.A*
        TracefreeQuadraticDivision.mix (upperPair b) (etaMatrix b) h=
      block (X b) 0*
        TracefreeQuadraticDivision.mix (upperPair b) (boundaryMatrix b 0) h+
      TracefreeQuadraticDivision.mix (upperPair b) (boundaryMatrix b 2) h := by
  have hb := congrArg (fun M : M8 (K:=K) => blockAt M 0 1)
    (normalized_division b u hd href hr he h)
  change blockAt (Q b*(fullMix b (etaMatrix b) h*inv (D b.physical 1))) 0 1=
    blockAt (X b*(fullMix b (boundaryMatrix b 0) h*inv (D b.physical 1))) 0 1+
      blockAt (fullMix b (boundaryMatrix b 2) h*inv (D b.physical 1)) 0 1 at hb
  rw [blockAt_even_mul _ _ (quadratic_even b hd),
    blockAt_even_mul _ _ (normalized_even b hd),upper_mix,upper_mix,upper_mix,
    block_quadratic b hd] at hb
  exact hb

theorem lower_form_division (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (hd : (D b.physical 1).det≠0) (href : (Lrow b 1).det≠0)
    (hr : b.r≠0) (he : EtaDivisionData.etaDen b.physical≠0) (O : M4 (K:=K)) :
    TracefreeQuadraticDivision.rightForm O (lowerPair b) (etaMatrix b)*
        TracefreeQuadraticDivision.quadratic (block (X b) 0) (cg b.physical) b.A=
      TracefreeQuadraticDivision.rightForm O (lowerPair b) (boundaryMatrix b 0)*
        block (X b) 0+
      TracefreeQuadraticDivision.rightForm O (lowerPair b) (boundaryMatrix b 2) :=
  TracefreeQuadraticDivision.rightForm_division O _ _ (lowerPair b) _ _ _
    (lower_division b u hd href hr he)

theorem upper_form_division (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (hd : (D b.physical 1).det≠0) (href : (Lrow b 1).det≠0)
    (hr : b.r≠0) (he : EtaDivisionData.etaDen b.physical≠0) (O : M4 (K:=K)) :
    TracefreeQuadraticDivision.quadratic (block (X b) 0) (cg b.physical) b.A*
        TracefreeQuadraticDivision.leftForm O (upperPair b) (etaMatrix b)=
      block (X b) 0*
        TracefreeQuadraticDivision.leftForm O (upperPair b) (boundaryMatrix b 0)+
      TracefreeQuadraticDivision.leftForm O (upperPair b) (boundaryMatrix b 2) :=
  TracefreeQuadraticDivision.leftForm_division O _ _ (upperPair b) _ _ _
    (upper_division b u hd href hr he)

/-- The first companion-polar contraction has the transposed original
reference shift as a factor. The form O may be any alternating form. -/
theorem lower_quadratic_factor (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (hd : (D b.physical 1).det≠0) (href : (Lrow b 1).det≠0)
    (hr : b.r≠0) (he : EtaDivisionData.etaDen b.physical≠0)
    (v : Fin 4 → K)
    (hv : IsUnit (CyclicAlternatingForms.cyclic (block (X b) 0) v))
    (O : M4 (K:=K)) (hO : O.transpose= -O) (x : K) :
    let Y := block (X b) 0
    let E := TracefreeQuadraticDivision.rightForm O (lowerPair b) (etaMatrix b)
    let A := TracefreeQuadraticDivision.rightForm O (lowerPair b) (boundaryMatrix b 0)
    let C := TracefreeQuadraticDivision.rightForm O (lowerPair b) (boundaryMatrix b 2)
    A*(x • Y-b.A • (1 : M4 (K:=K)))+
        C*((x+cg b.physical) • (1 : M4 (K:=K))-Y)=
      (Y+x • (1 : M4 (K:=K))).transpose*E*
        TracefreeQuadraticDivision.quadratic Y (cg b.physical) b.A := by
  dsimp only
  apply TracefreeQuadraticDivision.right_quadratic_factor (block (X b) 0)
    (TracefreeQuadraticDivision.rightForm O (lowerPair b) (etaMatrix b))
    (TracefreeQuadraticDivision.rightForm O (lowerPair b) (boundaryMatrix b 0))
    (TracefreeQuadraticDivision.rightForm O (lowerPair b) (boundaryMatrix b 2))
    (cg b.physical) b.A x v hv
  · exact TracefreeQuadraticDivision.rightForm_skew O _ _ hO rfl
  · exact TracefreeQuadraticDivision.rightForm_skew O _ _ hO rfl
  · exact TracefreeQuadraticDivision.rightForm_skew O _ _ hO rfl
  · exact lower_form_division b u hd href hr he O

/-- The dual contraction contains the same reference shift on the right,
using the same cyclic basis and no second cyclicity assumption. -/
theorem upper_shift_factor (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (hd : (D b.physical 1).det≠0) (href : (Lrow b 1).det≠0)
    (hr : b.r≠0) (he : EtaDivisionData.etaDen b.physical≠0)
    (v : Fin 4 → K)
    (hv : IsUnit (CyclicAlternatingForms.cyclic (block (X b) 0) v))
    (O : M4 (K:=K)) (hO : O.transpose= -O) (x : K) :
    let Y := block (X b) 0
    let E := TracefreeQuadraticDivision.leftForm O (upperPair b) (etaMatrix b)
    let A := TracefreeQuadraticDivision.leftForm O (upperPair b) (boundaryMatrix b 0)
    (x+cg b.physical) • E-Y*E+A=E*(Y+x • (1 : M4 (K:=K))).transpose := by
  dsimp only
  apply TracefreeQuadraticDivision.left_shift_factor (block (X b) 0)
    (TracefreeQuadraticDivision.leftForm O (upperPair b) (etaMatrix b))
    (TracefreeQuadraticDivision.leftForm O (upperPair b) (boundaryMatrix b 0))
    (TracefreeQuadraticDivision.leftForm O (upperPair b) (boundaryMatrix b 2))
    (cg b.physical) b.A x v hv
  · exact TracefreeQuadraticDivision.leftForm_skew O _ _ hO rfl
  · exact TracefreeQuadraticDivision.leftForm_skew O _ _ hO rfl
  · exact TracefreeQuadraticDivision.leftForm_skew O _ _ hO rfl
  · exact upper_form_division b u hd href hr he O

end Brent.Paper2.Nonlinear.Receiving.DonorTracefreeContractions
