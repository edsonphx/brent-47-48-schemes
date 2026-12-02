import Brent.Paper2.Nonlinear.PhysicalReferencePolynomialProduct
import Brent.Paper2.Nonlinear.SourceAlternatingWeighted

/-! A quadratic word for the original weighted tangent sandwich.
Its Pfaffian factor is retained at singular receiving references.
Neither Q, eta, the weighted source, nor the common Omega Pfaffian
is inverted or assumed nonzero. -/
namespace Brent.Paper2.Nonlinear.Receiving.PhysicalTangentSandwich

open PhysicalSource SourceAlternating SourceAffineBinding CubicBalance
open ActualAffineInverse ActualOddRulingDegree
open PhysicalReference (refR weightedZ)
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem omega_pf_block (b : Base K) (g : Fin 2) :
    pf (block (Om b) g)=pf (omega b) := by
  have hp (q : Base K) : pf (omega q)=
      -q.T*q.r*(q.A+1)*(q.s+q.r)*(q.s*q.r+1) :=
    PhysicalSource.omega_pf q
  fin_cases g
  · rw [(omega_block b).1]
  · rw [(omega_block b).2,hp,hp]
    simp only [PhysicalSource.flip]
    ring

/-- The polynomial source factor gives skewness without cancelling r. -/
theorem weighted_block_skew (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0) (g : Fin 2) :
    (block (weightedZ b) g).transpose= -block (weightedZ b) g := by
  have hs (p : Base K) :
      (zWeight p • (col p*zNumer p*col p)).transpose=
        -(zWeight p • (col p*zNumer p*col p)) := by
    simp only [zNumer_polynomial_factor]
    have ht : (tiny p).transpose= -tiny p := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [tiny,SkewProduct.skew,Matrix.transpose_apply,Matrix.neg_apply]
    simp only [Matrix.transpose_smul,Matrix.transpose_mul,col_transpose,ht,
      Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_neg,Matrix.neg_mul,
      smul_neg,mul_assoc]
  obtain ⟨h0,h1⟩ := Z_blocks b u hd hc
  fin_cases g
  · rw [h0]
    exact hs _
  · rw [h1]
    exact hs _

/-- The original eight-dimensional source sandwich has a full Gram
Pfaffian factor and an explicit quadratic remaining reference word. -/
theorem middle_sandwich (b : GraphBase K) (u : UnitOpen b.physical)
    (x : K) (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0) :
    (padj (Gfull b x)*Lfull b x).transpose*weightedZ b*
        (padj (Gfull b x)*Lfull b x) =
      (pg b x*pf (omega b.physical)) •
        padj (refR b x*padj (weightedZ b)*(refR b x).transpose) := by
  let J := padj (Gfull b x)*Lfull b x
  have hJ : even J := even_mul (padj_even _) (L_even b x)
  have hZ : even (weightedZ b) := Z_even b u hd
  change J.transpose*weightedZ b*J=_
  apply SourceAffineBinding.even_eq_of_blocks _ _
    (even_mul (even_mul (even_transpose hJ) hZ) hJ)
    (even_smul _ (padj_even _))
  intro g
  have hleft : block (J.transpose*weightedZ b*J) g =
      (block J g).transpose*block (weightedZ b) g*block J g := by
    rw [block_mul _ _ (even_mul (even_transpose hJ) hZ),
      block_mul _ _ (even_transpose hJ),block_transpose]
  have hJB : block J g=
      PfaffianAdjugate.adj (entries (block (Gfull b x) g))*
        block (Lfull b x) g := by
    rw [J,block_mul _ _ (padj_even _),padj_block]
  have hN : block (refR b x*padj (weightedZ b)*(refR b x).transpose) g =
      block (refR b x) g*PfaffianAdjugate.adj (entries (block (weightedZ b) g))*
        (block (refR b x) g).transpose := by
    rw [block_mul _ _ (even_mul (reference_even b x) (padj_even _)),
      block_mul _ _ (reference_even b x),padj_block,block_transpose]
  rw [hleft,block_smul,padj_block,hN]
  simp only [hJB]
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
    rw [← block_transpose,PhysicalReference.omega_skew] <;> rfl
  have h := PfaffianCofactorSandwich.middle_sandwich
    (block (refR b x) g) (entries (block (Om b.physical) g))
    (entries (block (weightedZ b) g))
  rw [← skew_of_transpose _ hO,
    ← skew_of_transpose _ (weighted_block_skew b u hd hc g)] at h
  change
    (PfaffianAdjugate.adj (entries
        ((block (refR b x) g).transpose*block (Om b.physical) g*
          block (refR b x) g))*(block (refR b x) g).transpose*
        block (Om b.physical) g).transpose*
      block (weightedZ b) g*
      (PfaffianAdjugate.adj (entries
        ((block (refR b x) g).transpose*block (Om b.physical) g*
          block (refR b x) g))*(block (refR b x) g).transpose*
        block (Om b.physical) g) =
    (pf ((block (refR b x) g).transpose*block (Om b.physical) g*
        block (refR b x) g)*pf (block (Om b.physical) g)) •
      PfaffianAdjugate.adj (entries
        (block (refR b x) g*PfaffianAdjugate.adj (entries (block (weightedZ b) g))*
          (block (refR b x) g).transpose)) at h
  have hp : pf (block (Gfull b x) g)=pg b x := by
    fin_cases g
    · rfl
    · exact (pfG_common b u x).symm
  rw [← hG,omega_pf_block,hp] at h
  simpa only [hL,mul_assoc] using h

/-- The remaining weighted word is a quadratic in the original
receiving parameter, with no denominator introduced. -/
theorem quadratic_expansion (b : GraphBase K) (x : K) :
    padj (refR b x*padj (weightedZ b)*(refR b x).transpose) =
      padj (R b.physical 0*padj (weightedZ b)*(R b.physical 0).transpose)+
      x • padj (R b.physical 0*padj (weightedZ b)*(R b.physical 1).transpose+
        R b.physical 1*padj (weightedZ b)*(R b.physical 0).transpose)+
      x^2 • padj (R b.physical 1*padj (weightedZ b)*(R b.physical 1).transpose) := by
  have hp : refR b x*padj (weightedZ b)*(refR b x).transpose =
      R b.physical 0*padj (weightedZ b)*(R b.physical 0).transpose+
      x • (R b.physical 0*padj (weightedZ b)*(R b.physical 1).transpose+
        R b.physical 1*padj (weightedZ b)*(R b.physical 0).transpose)+
      x^2 • (R b.physical 1*padj (weightedZ b)*(R b.physical 1).transpose) := by
    simp only [refR,cache_eq,Matrix.transpose_add,Matrix.transpose_smul,
      Matrix.add_mul,Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,
      smul_add,smul_smul,pow_two]
    module
  rw [hp,padj_linear,padj_linear]

end Brent.Paper2.Nonlinear.Receiving.PhysicalTangentSandwich
