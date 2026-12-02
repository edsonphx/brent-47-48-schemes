import Brent.Paper2.Nonlinear.ActualOddRulingDegree
import Brent.Paper2.Nonlinear.PfaffianCofactorSandwich

/-! The full original reference pencil has a polynomial weighted inverse.
The two parity blocks retain the same original Gram Pfaffian. No
receiving-reference determinant is needed for this product or its
donor-shift resolvent specialization. -/
namespace Brent.Paper2.Nonlinear.Receiving.PhysicalReferencePolynomialProduct

open PhysicalSource SourceAlternating CubicBalance SourceAffineBinding
open ActualAffineInverse ActualOddRulingDegree ActualDonorDivision
open PhysicalReference (refR)
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- Assemble the two original four-dimensional congruence products.
The conclusion is valid even if the receiving reference is singular. -/
theorem reference_product (b : GraphBase K) (u : UnitOpen b.physical) (x : K) :
    refR b x*padj (Gfull b x)*Lfull b x=pg b x • (1 : M8 (K:=K)) := by
  apply SourceAffineBinding.even_eq_of_blocks _ _
    (even_mul (even_mul (reference_even b x) (padj_even _)) (L_even b x))
    (even_smul _ even_one)
  intro g
  rw [block_mul _ _ (even_mul (reference_even b x) (padj_even _)),
    block_mul _ _ (reference_even b x),padj_block,block_smul,block_one]
  have hL : block (Lfull b x) g=
      (block (refR b x) g).transpose*block (Om b.physical) g := by
    rw [Lfull,block_mul _ _ (even_transpose (reference_even b x)),block_transpose]
  have hG : block (Gfull b x) g=
      (block (refR b x) g).transpose*block (Om b.physical) g*
        block (refR b x) g := by
    rw [Gfull,block_mul _ _
      (even_mul (even_transpose (reference_even b x)) (omega_even _)),
      block_mul _ _ (even_transpose (reference_even b x)),block_transpose]
  have hO : (block (Om b.physical) g).transpose= -block (Om b.physical) g := by
    rw [← block_transpose,PhysicalReference.omega_skew]
    rfl
  have h := PfaffianCofactorSandwich.reference_right_product
    (block (refR b x) g) (entries (block (Om b.physical) g))
  rw [← skew_of_transpose _ hO] at h
  change (block (refR b x) g*
      PfaffianAdjugate.adj (entries
        ((block (refR b x) g).transpose*block (Om b.physical) g*
          block (refR b x) g)))*
      ((block (refR b x) g).transpose*block (Om b.physical) g)=
    pf ((block (refR b x) g).transpose*block (Om b.physical) g*
      block (refR b x) g) • (1 : M4 (K:=K)) at h
  rw [← hG,← hL] at h
  have hp : pf (block (Gfull b x) g)=pg b x := by
    fin_cases g
    · rfl
    · exact (pfG_common b u x).symm
  rw [hp] at h
  exact h

/-- Only the original donor reference and donor shift are inverted.
The receiving-reference determinant is absent. -/
theorem reference_resolvent (b : GraphBase K) (u : UnitOpen b.physical)
    (x : K) (hd : (D b.physical 1).det≠0)
    (hx : (shift (X b) x).det≠0) :
    refR b x*padj (Gfull b x)*Lrow b 1 =
      pg b x • inv (shift (X b) x) := by
  have h := reference_product b u x
  change refR b x*padj (Gfull b x)*
    ((refR b x).transpose*Om b.physical)=pg b x • (1 : M8 (K:=K)) at h
  rw [PhysicalReference.reference_linear b u hd x] at h
  have hi := congrArg (fun M : M8 (K:=K) => M*inv (shift (X b) x)) h
  simp only [mul_assoc,inv_right _ hx,mul_one,Matrix.smul_mul,one_mul] at hi
  simpa only [mul_assoc] using hi

end Brent.Paper2.Nonlinear.Receiving.PhysicalReferencePolynomialProduct
