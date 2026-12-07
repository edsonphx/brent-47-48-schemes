import Brent.Paper2.Nonlinear.PhysicalReferencePolynomialProduct
import Brent.Paper2.Nonlinear.SourceAlternatingWeighted

/-! A quadratic word for the original weighted tangent sandwich.
Its Pfaffian factor is retained at singular receiving references.
Neither Q, eta, the weighted source, nor the common Omega Pfaffian
is inverted or assumed nonzero. -/
namespace Brent.Paper2.Nonlinear.Receiving.PhysicalTangentSandwich

open PhysicalSource SourceAlternating SourceAffineBinding CubicBalance
open ActualAffineInverse ActualOddRulingDegree ActualDonorDivision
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
    dsimp only [J]
    rw [block_mul _ _ (padj_even _),padj_block]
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


theorem gram_right_product (b : GraphBase K) (u : UnitOpen b.physical) (x : K) :
    padj (Gfull b x)*Gfull b x=pg b x • (1 : M8 (K:=K)) := by
  apply SourceAffineBinding.even_eq_of_blocks _ _
    (even_mul (padj_even _) (G_even b x)) (even_smul _ even_one)
  intro g
  rw [block_mul _ _ (padj_even _),padj_block,block_smul,block_one]
  have hs : (block (Gfull b x) g).transpose= -block (Gfull b x) g := by
    rw [← block_transpose,G_skew] <;> rfl
  have h := PfaffianAdjugate.right (entries (block (Gfull b x) g))
  rw [← skew_of_transpose _ hs] at h
  change PfaffianAdjugate.adj (entries (block (Gfull b x) g))*block (Gfull b x) g=
    pf (block (Gfull b x) g) • (1 : M4 (K:=K)) at h
  have hp : pf (block (Gfull b x) g)=pg b x := by
    fin_cases g
    · rfl
    · exact (pfG_common b u x).symm
  simpa only [hp] using h

theorem middle_receiver_product (b : GraphBase K) (u : UnitOpen b.physical) (x : K) :
    (padj (Gfull b x)*Lfull b x)*(refR b x*padj (Gfull b x)) =
      pg b x • padj (Gfull b x) := by
  calc
    _ = (padj (Gfull b x)*Gfull b x)*padj (Gfull b x) := by
      simp only [Gfull,Lfull,mul_assoc]
    _ = _ := by rw [gram_right_product b u x,Matrix.smul_mul,one_mul]

/-- A full Gram Pfaffian divides the original reference-source sandwich.
This form has no extra Omega Pfaffian and needs no cancellation. -/
theorem reference_sandwich (b : GraphBase K) (u : UnitOpen b.physical)
    (x : K) (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0) :
    (refR b x*padj (Gfull b x))*weightedZ b*(padj (Gfull b x)*Lfull b x) =
      pg b x • (padj (Om b.physical)*
        padj (refR b x*padj (weightedZ b)*(refR b x).transpose)) := by
  let E := refR b x*padj (Gfull b x)
  let J := padj (Gfull b x)*Lfull b x
  have hE : even E := even_mul (reference_even b x) (padj_even _)
  have hJ : even J := even_mul (padj_even _) (L_even b x)
  have hZ : even (weightedZ b) := Z_even b u hd
  change E*weightedZ b*J=_
  apply SourceAffineBinding.even_eq_of_blocks _ _
    (even_mul (even_mul hE hZ) hJ)
    (even_smul _ (even_mul (padj_even _) (padj_even _)))
  intro g
  have hEB : block E g=block (refR b x) g*
      PfaffianAdjugate.adj (entries (block (Gfull b x) g)) := by
    dsimp only [E]
    rw [block_mul _ _ (reference_even b x),padj_block]
  have hJB : block J g=PfaffianAdjugate.adj (entries (block (Gfull b x) g))*
      block (Lfull b x) g := by
    dsimp only [J]
    rw [block_mul _ _ (padj_even _),padj_block]
  have hN : block (refR b x*padj (weightedZ b)*(refR b x).transpose) g =
      block (refR b x) g*PfaffianAdjugate.adj (entries (block (weightedZ b) g))*
        (block (refR b x) g).transpose := by
    rw [block_mul _ _ (even_mul (reference_even b x) (padj_even _)),
      block_mul _ _ (reference_even b x),padj_block,block_transpose]
  rw [block_mul _ _ (even_mul hE hZ),block_mul _ _ hE,
    block_smul,block_mul _ _ (padj_even _),padj_block,padj_block,hN,hEB,hJB]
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
  have h := PfaffianCofactorSandwich.reference_sandwich
    (block (refR b x) g) (entries (block (Om b.physical) g))
    (entries (block (weightedZ b) g))
  rw [← skew_of_transpose _ hO,
    ← skew_of_transpose _ (weighted_block_skew b u hd hc g)] at h
  have hp : pf (block (Gfull b x) g)=pg b x := by
    fin_cases g
    · rfl
    · exact (pfG_common b u x).symm
  have ht :
      (block (refR b x) g*PfaffianAdjugate.adj (entries (block (Gfull b x) g)))*
        block (weightedZ b) g*
        (PfaffianAdjugate.adj (entries (block (Gfull b x) g))*block (Lfull b x) g)=
      pf (block (Gfull b x) g) •
        (PfaffianAdjugate.adj (entries (block (Om b.physical) g))*
          PfaffianAdjugate.adj (entries
            (block (refR b x) g*PfaffianAdjugate.adj (entries (block (weightedZ b) g))*
              (block (refR b x) g).transpose))) := by
    simpa only [hG,hL,mul_assoc] using h
  simpa only [hp] using ht

/-- A donor commuting with the original normalized donor operator can be
pulled outside the weighted tangent sandwich. Only the donor shift is
inverted; the receiving reference and Q may be singular. -/
theorem right_contraction (b : GraphBase K) (u : UnitOpen b.physical)
    (x : K) (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0)
    (hx : (shift (X b) x).det≠0) (B : M8 (K:=K))
    (hB : Commute (B*inv (D b.physical 1)) (X b)) :
    (refR b x*padj (Gfull b x))*(Lrow b 1*Q b*B)*
        (padj (Gfull b x)*Lfull b x) =
      pg b x • (B*inv (D b.physical 1)*padj (Om b.physical)*
        padj (refR b x*padj (weightedZ b)*(refR b x).transpose)) := by
  let N := B*inv (D b.physical 1)
  let E := refR b x*padj (Gfull b x)
  let J := padj (Gfull b x)*Lfull b x
  have hNX : Commute N (X b) := hB
  have hNQ : Commute N (Q b) := by
    rw [Q,cache_eq]
    exact ((hNX.mul_right hNX).sub_right
      (DonorCompatibility.commute_smul _ _ _ hNX)).sub_right
      (DonorCompatibility.commute_smul _ _ _ (DonorCompatibility.commute_one _))
  have hNS : Commute N (shift (X b) x) := by
    rw [shift]
    exact hNX.add_right
      (DonorCompatibility.commute_smul _ _ _ (DonorCompatibility.commute_one _))
  have hNE : Commute N (E*Lrow b 1) := by
    change Commute N ((refR b x*padj (Gfull b x))*Lrow b 1)
    rw [PhysicalReferencePolynomialProduct.reference_resolvent b u x hd hx]
    exact DonorCompatibility.commute_smul _ _ _
      (DonorCompatibility.commute_inverse _ _ hx hNS)
  have hBrec : N*D b.physical 1=B := by
    dsimp only [N]
    rw [mul_assoc,inv_left _ hd,mul_one]
  have hW : weightedZ b=Lrow b 1*Q b*D b.physical 1 := by
    rw [weightedZ,cache_eq] <;> rfl
  change E*(Lrow b 1*Q b*B)*J=
    pg b x • (N*padj (Om b.physical)*
      padj (refR b x*padj (weightedZ b)*(refR b x).transpose))
  calc
    _ = (E*Lrow b 1)*(Q b*N)*D b.physical 1*J := by
      rw [← hBrec]
      simp only [mul_assoc]
    _ = ((E*Lrow b 1)*N)*Q b*D b.physical 1*J := by
      rw [← hNQ.eq]
      simp only [mul_assoc]
    _ = N*(E*weightedZ b*J) := by
      rw [← hNE.eq,hW]
      simp only [mul_assoc]
    _ = _ := by
      rw [show E*weightedZ b*J=
        pg b x • (padj (Om b.physical)*
          padj (refR b x*padj (weightedZ b)*(refR b x).transpose)) from
        reference_sandwich b u x hd hc]
      simp only [Matrix.mul_smul,mul_assoc]

end Brent.Paper2.Nonlinear.Receiving.PhysicalTangentSandwich
