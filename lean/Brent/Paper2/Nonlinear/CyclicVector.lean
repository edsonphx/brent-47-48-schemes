import Brent.Paper2.Nonlinear.WeightedCyclicCompletionSingleAxis
import Brent.Paper2.Nonlinear.MarkedOddNumerator

/-! development contributor. A direct physical polynomial certificate with 28
scalar entries, using the original (unweighted) cyclic generator.
The generator is cleared by the actual reference determinant;
the four row interpolation coefficients are cleared by the
actual four-by-four row-basis determinant. No new inverse or
generic ordered-root specialization occurs in the certificate.

The 28 entries are still obligations, not asserted zero. -/
namespace Brent.Paper2.Nonlinear.CyclicVector
open scoped BigOperators
open Residual Receiving
open RelativeSourceSubstitution (K)
open RelativeSpectralCoordinates
open ActualReceiverRemainder (value iRef iRef_nonzero)
open ActualReceiverCyclic (gen gen_grade ref_grade basis_nonzero cyclic)
noncomputable section

abbrev Mat := Matrix (Fin 8) (Fin 8) K

/-- Polynomial in the original physical receiving slices. -/
def clearedGen : Mat := value 2*iRef.adjugate

theorem clearedGen_eq : clearedGen=iRef.det • gen := by
  rw [clearedGen,ActualReceiverRemainder.adj_eq_scaled _ iRef_nonzero,
    Matrix.mul_smul] <;> rfl

theorem cleared_power (n : Nat) :
    clearedGen^n=iRef.det^n • gen^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      clearedGen^(n+1)=clearedGen^n*clearedGen := pow_succ _ _
      _=(iRef.det^n • gen^n)*(iRef.det • gen) := by
        rw [ih,clearedGen_eq]
      _=iRef.det^(n+1) • gen^(n+1) := by
        simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,pow_succ]

theorem cleared_grade : Graded 1 clearedGen := by
  rw [clearedGen_eq]
  exact graded_smul gen_grade _

def certBasis : Matrix (Fin 4) (Fin 4) K :=
  rowBasis clearedGen iRef 1

def diagonalScale : Matrix (Fin 4) (Fin 4) K :=
  Matrix.diagonal (fun j => iRef.det^(2*j.val+1))

/-- The existing rational-anchor row basis remains a unit after
clearing the original reference denominator, by column scaling. -/
theorem basis_scaling :
    certBasis=rowBasis gen iRef 1*diagonalScale := by
  ext i j
  simp only [certBasis,rowBasis,cleared_power,Matrix.smul_mul,
    Matrix.smul_apply,smul_eq_mul,diagonalScale,Matrix.mul_diagonal]
  exact mul_comm _ _

theorem certBasis_nonzero : certBasis.det≠0 := by
  rw [basis_scaling,Matrix.det_mul,diagonalScale,Matrix.det_diagonal]
  apply mul_ne_zero (basis_nonzero 1)
  exact Finset.prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ iRef_nonzero)

def numeratorCoeffs : Fin 4 → K :=
  certBasis.adjugate.mulVec (rowData (value 3) 1)

def scaledFit : Mat :=
  ∑ l : Fin 4,numeratorCoeffs l • (clearedGen^(2*l.val+1)*iRef)

/-- No inverse occurs in this residual after the original physical
receiving slices have been supplied. -/
def residual : Mat := certBasis.det • value 3-scaledFit

theorem numerator_row :
    certBasis.mulVec numeratorCoeffs=certBasis.det • rowData (value 3) 1 := by
  unfold numeratorCoeffs
  rw [Matrix.mulVec_mulVec,Matrix.mul_adjugate]
  funext i
  change (∑ j : Fin 4,
    (certBasis.det*(1 : Matrix (Fin 4) (Fin 4) K) i j)*
      rowData (value 3) 1 j)=certBasis.det*rowData (value 3) 1 i
  simp only [mul_assoc,← Finset.mul_sum]
  change certBasis.det*((1 : Matrix (Fin 4) (Fin 4) K).mulVec
    (rowData (value 3) 1)) i=_
  rw [Matrix.one_mulVec]

theorem value3_grade : Graded 1 (value 3) := by
  exact RelativeActualPair.receiving_grade 3

theorem scaledFit_grade : Graded 1 scaledFit := by
  unfold scaledFit
  apply graded_sum
  intro l _
  exact graded_smul (graded_basis clearedGen iRef cleared_grade ref_grade 1 l) _

theorem residual_grade : Graded 1 residual :=
  graded_sub (graded_smul value3_grade _) scaledFit_grade

/-- All four potentially nonzero first-row entries are identities
by construction; this does not assume physical commutation. -/
theorem residual_first_row (j : Fin 8) : residual 0 j=0 := by
  have hr : rowData scaledFit 1=certBasis.det • rowData (value 3) 1 :=
    (row_reconstruction clearedGen iRef 1 numeratorCoeffs).trans numerator_row
  have hz : rowData residual 1=0 := by
    funext i
    have hh := congrFun hr i
    change scaledFit 0 (Fin.ofNat 8 (i.val+4))=
      certBasis.det*value 3 0 (Fin.ofNat 8 (i.val+4)) at hh
    change certBasis.det*value 3 0 (Fin.ofNat 8 (i.val+4))-
      scaledFit 0 (Fin.ofNat 8 (i.val+4))=0
    rw [hh,sub_self]
  exact row_zero_of_grade residual 1 residual_grade hz j

/-- Three upper and four lower physical rows, four entries each.
The other 36 matrix entries vanish by grading or interpolation. -/
def Certificate : Prop :=
  ∀ i j : Fin 8, i≠0 → (i.val/4+j.val/4)%2=1 → residual i j=0

theorem residual_zero (h : Certificate) : residual=0 := by
  ext i j
  change residual i j=0
  by_cases hi : i=0
  · subst i
    exact residual_first_row j
  · by_cases hp : (i.val/4+j.val/4)%2=1
    · exact h i j hi hp
    · exact residual_grade i j hp

theorem fit_commutes : Commute gen (scaledFit*inv iRef) := by
  have hf : scaledFit*inv iRef=
      ∑ l : Fin 4,numeratorCoeffs l • clearedGen^(2*l.val+1) := by
    simp only [scaledFit,Finset.sum_mul,Matrix.smul_mul,mul_assoc,
      inv_right _ iRef_nonzero,mul_one]
  have hg : Commute gen clearedGen := by
    rw [clearedGen_eq]
    show gen*(iRef.det • gen)=(iRef.det • gen)*gen
    rw [Matrix.mul_smul,Matrix.smul_mul]
  rw [hf]
  show _*_=_*_
  simp only [Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
  apply Finset.sum_congr rfl
  intro l _
  rw [(hg.pow_right _).eq]

/-- The certificate proves the original normalized odd commutator
without assuming a centralizer relation for its unknown defect. -/
theorem commute_of_certificate (h : Certificate) :
    Commute gen (value 3*inv iRef) := by
  have he : certBasis.det • value 3=scaledFit :=
    sub_eq_zero.mp (residual_zero h)
  have hs : Commute gen (certBasis.det • (value 3*inv iRef)) := by
    rw [← Matrix.smul_mul,he]
    exact fit_commutes
  have hh := hs.eq
  simp only [Matrix.mul_smul,Matrix.smul_mul] at hh
  show gen*(value 3*inv iRef)=(value 3*inv iRef)*gen
  ext i j
  apply mul_left_cancel₀ certBasis_nonzero
  exact congrFun (congrFun hh i) j

/-- Conversely, an actual commuting slice must match this unique
interpolant. Hence the reduction loses no information. -/
theorem certificate_of_commute (h : Commute gen (value 3*inv iRef)) :
    Certificate := by
  have hs : Commute gen ((certBasis.det • value 3)*inv iRef) := by
    show gen*((certBasis.det • value 3)*inv iRef)=
      ((certBasis.det • value 3)*inv iRef)*gen
    simp only [Matrix.smul_mul,Matrix.mul_smul,h.eq]
  have he := eq_of_cyclic_row gen iRef (inv iRef)
    (certBasis.det • value 3) scaledFit
    (inv_left _ iRef_nonzero) (inv_right _ iRef_nonzero)
    cyclic hs fit_commutes (fun j => sub_eq_zero.mp (residual_first_row j))
  intro i j _ _
  have hz : residual=0 := sub_eq_zero.mpr he
  rw [hz,Matrix.zero_apply]

theorem certificate_iff : Certificate ↔ Commute gen (value 3*inv iRef) :=
  ⟨commute_of_certificate,certificate_of_commute⟩

end
end Brent.Paper2.Nonlinear.CyclicVector
