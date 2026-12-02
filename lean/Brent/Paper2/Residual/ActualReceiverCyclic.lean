import Brent.Paper2.Residual.ReceivingCyclicReduction
import Brent.Paper2.Residual.ActualReceiverBlockCertificate
import Brent.Paper2.Residual.GradedKrylovBasis
import Brent.Paper2.Residual.GradedMatrixSpecialization
import Brent.Paper2.Geometry.AbsoluteCommonTotal

/-! The actual normalized odd receiving slice is cyclic over the
same formal source as the cubic root. In particular the third pair
is redundant: commutation with this one matrix already puts both
other slices in its polynomial algebra. The cyclicity checks use
only the original rational residue and the existing regular lifts.

This removes one independent polynomial divisibility obligation.
It does not assert the two remaining divisibilities. -/
namespace Brent.Paper2.Residual.ActualReceiverCyclic
open scoped BigOperators
open Nonlinear Receiving RegularAt
open RelativeSourceSubstitution (K ctx)
open RelativeSpectralCoordinates (krylov rowBasis det_unit_of_regular krylov_regular rowBasis_regular Graded graded_mul recovered recovered_slice)
open ActualReceiverRemainder (M value iRef iRef_nonzero)
open ActualReceiverBlockCertificate (blockNumerator commute_of_block)
open ActualReceiverAffine (cubic)
noncomputable section

def anchorReference : Matrix (Fin 8) (Fin 8) Rat :=
  receiving anchorSource anchorInput 1

def anchorGenerator : Matrix (Fin 8) (Fin 8) Rat :=
  receiving anchorSource anchorInput 2*inv anchorReference

def gen : M := value 2*inv iRef

theorem anchor_reference_nonzero : anchorReference.det≠0 := by
  exact RelativeCommuteTransport.old_anchor_nonzero 0

theorem ref_regular : MatAt ctx iRef anchorReference :=
  RelativeAggregateRegular.receiving_regular 1

theorem gen_regular : MatAt ctx gen anchorGenerator :=
  matrix_mul ctx (RelativeAggregateRegular.receiving_regular 2)
    (matrix_inv ctx ref_regular anchor_reference_nonzero)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem anchor_cyclic : (krylov anchorGenerator).det≠0 := by
  simpa only [anchorGenerator,anchorReference] using ReceivingCyclicReduction.anchor_cyclic

theorem cyclic : IsUnit (krylov gen) :=
  det_unit_of_regular ctx (krylov_regular ctx gen_regular) anchor_cyclic

theorem ref_grade : Graded 0 iRef := RelativeActualPair.receiving_grade 1

theorem gen_grade : Graded 1 gen := by
  unfold gen
  exact graded_mul (RelativeActualPair.receiving_grade 2)
    (RelativeActualPair.graded_inv_even iRef ref_grade iRef_nonzero)

private theorem anchor_graded_residue
    {A F : Type*} [CommRing A] [Field F] (C : RegularAt.Context A F)
    {G : Matrix (Fin 8) (Fin 8) F} {G₀ : Matrix (Fin 8) (Fin 8) Rat} {e : Nat}
    (hG : RegularAt.MatAt C G G₀) (hg : Graded e G) : Graded e G₀ := by
  obtain ⟨L,he,hm⟩ := RegularAt.matrix_lift C hG
  rw [← hm]
  apply GradedMatrixSpecialization.graded_of_injective_lift C.emb C.mark C.inj L
  rwa [he]

/-- Both original rational row bases follow from the one original
cyclicity certificate and the receiving reference unit. No separate
four-dimensional determinant replay is required. -/
theorem anchor_basis (e : Fin 2) :
    (rowBasis anchorGenerator anchorReference e).det≠0 := by
  have hG := anchor_graded_residue ctx gen_regular gen_grade
  have hR := anchor_graded_residue ctx ref_regular ref_grade
  have hcyc : IsUnit (krylov anchorGenerator) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr anchor_cyclic)
  have hu : IsUnit anchorReference :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr anchor_reference_nonzero)
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (GradedKrylovBasis.rowBasis_isUnit anchorGenerator anchorReference hG hR hcyc hu e)).ne_zero

/-- The actual marked row bases are units directly over the original
formal field, with the unchanged generator, reference and row order. -/
theorem basis_nonzero (e : Fin 2) :
    (rowBasis gen iRef e).det≠0 := by
  have hu : IsUnit iRef :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr iRef_nonzero)
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (GradedKrylovBasis.rowBasis_isUnit gen iRef gen_grade ref_grade cyclic hu e)).ne_zero

/-- The actual even or odd slice lies in the single normalized
generator algebra once its commutator with the generator is zero. -/
theorem slice_recovery (h : Fin 4)
    (hc : Commute gen (value h*inv iRef)) :
    value h*inv iRef=
      ∑ l : Fin 4,
        recovered gen iRef (value h) (Fin.ofNat 2 (h.val/2)) l •
          gen^(2*l.val+h.val/2) := by
  let e : Fin 2 := Fin.ofNat 2 (h.val/2)
  have he : e.val=h.val/2 := by
    fin_cases h <;> decide
  have hg : Graded e.val (value h) := by
    rw [he]
    exact RelativeActualPair.receiving_grade h
  have hr := recovered_slice gen iRef (value h) e gen_grade ref_grade hg
    iRef_nonzero cyclic hc (basis_nonzero e)
  have heq := congrArg (fun A : M => A*inv iRef) hr
  simpa only [Finset.sum_mul,Matrix.smul_mul,mul_assoc,
    inv_right _ iRef_nonzero,mul_one,he] using heq

theorem polynomial_commutes (a b : Fin 4 → K) (e f : Nat) :
    Commute (∑ l : Fin 4,a l • gen^(2*l.val+e))
      (∑ l : Fin 4,b l • gen^(2*l.val+f)) := by
  show _*_=_*_
  simp only [Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [smul_smul,← pow_add]
  rw [mul_comm (a i),Nat.add_comm (2*i.val+e)]

theorem remaining_cross
    (h02 : Commute (value 0*inv iRef) (value 2*inv iRef))
    (h23 : Commute (value 2*inv iRef) (value 3*inv iRef)) :
    Commute (value 0*inv iRef) (value 3*inv iRef) := by
  rw [slice_recovery 0 h02.symm,slice_recovery 3 h23]
  exact polynomial_commutes _ _ _ _

/-- Two actual polynomial divisibility checks suffice: the (0,3)
check has been eliminated by exact marked cyclicity. -/
theorem receiving_of_two_blocks
    (h02 : ∀ i j, cubic∣blockNumerator 0 2 i j)
    (h23 : ∀ i j, cubic∣blockNumerator 2 3 i j) :
    ActualPhysicalClosure.ReceivingCompatible := by
  have h0 := commute_of_block 0 2 h02
  have h1 := commute_of_block 2 3 h23
  exact ActualReceiverRemainder.receiving_of_commutes h0
    (remaining_cross h0 h1) h1

theorem core_lower_of_two_blocks
    (h02 : ∀ i j, cubic∣blockNumerator 0 2 i j)
    (h23 : ∀ i j, cubic∣blockNumerator 2 3 i j) :
    (9 : WithBot ℕ∞) ≤ ringKrullDim ActualCore.MarkedRing :=
  Geometry.AbsoluteCoreRecovery.core_dimension_of_receiving
    (receiving_of_two_blocks h02 h23)

end
end Brent.Paper2.Residual.ActualReceiverCyclic
