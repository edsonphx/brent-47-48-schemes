import Brent.Paper2.Nonlinear.GraphRemainderBoundary

/-! The remaining graph coefficient calculation can use the two
four-dimensional parity blocks. The actual A and C boundary rows
are replaced by their polynomial source numerators, and the Q
inverse is replaced by a determinant-cleared four-dimensional
adjugate. No graph-root or eta value is used in these identities. -/
namespace Brent.Paper2.Nonlinear.Receiving.GraphRemainder
open PhysicalSource CubicBalance CrossComplement
open ActualDonorCancellation ActualDonorDivision
open DonorDivisionActualCoefficients DonorDivisionPolynomial DonorDivisionBoundary
open ActualMixedCubic (block_inv block_det_ne)
open SpectralCofactorSource (adj4 adj4_inverse)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def paritySource (b : GraphBase K) (g : Fin 2) : PhysicalSource.Base K :=
  if g=0 then b.physical else flip b.physical

def rawNormalized (b : GraphBase K) (M : M2 (K:=K)) (h g k : Fin 2) : M4 (K:=K) :=
  DonorDivisionDescent.rawMix (paritySource b g) M h*
    inv (block (D b.physical 1) k)

def rawA (b : GraphBase K) (h g k : Fin 2) : M4 (K:=K) :=
  rawNormalized b (aScale b.physical • oddAN b.physical) h g k

def rawC (b : GraphBase K) (h g k : Fin 2) : M4 (K:=K) :=
  rawNormalized b (aScale b.physical • cNumer b.physical) h g k

theorem rawNormalized_exact (b : GraphBase K) (M : M2 (K:=K))
    (hd : (D b.physical 1).det≠0) (h g k : Fin 2) (hgk : g≠k) :
    blockAt (fullMix b M h*inv (D b.physical 1)) g k=
      rawNormalized b M h g k := by
  have hev := donor_even b.physical 1 (by decide)
  rw [blockAt_right_even _ _ (even_inv hev hd),← block_inv _ hev hd,
    fullMix_block,if_neg hgk]
  rfl

theorem rawA_exact (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (hd : (D b.physical 1).det≠0) (h g k : Fin 2) (hgk : g≠k) :
    blockAt (Ba b h*inv (D b.physical 1)) g k=rawA b h g k := by
  unfold Ba rawA
  rw [← boundaryA_binding b u]
  exact rawNormalized_exact b _ hd h g k hgk

theorem rawC_exact (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (hd : (D b.physical 1).det≠0) (h g k : Fin 2) (hgk : g≠k) :
    blockAt (Bc b h*inv (D b.physical 1)) g k=rawC b h g k := by
  unfold Bc rawC
  rw [← boundaryC_binding b u]
  exact rawNormalized_exact b _ hd h g k hgk

private theorem at_add (M N : M8 (K:=K)) (g k : Fin 2) :
    blockAt (M+N) g k=blockAt M g k+blockAt N g k := rfl

private theorem at_sub (M N : M8 (K:=K)) (g k : Fin 2) :
    blockAt (M-N) g k=blockAt M g k-blockAt N g k := rfl

private theorem at_neg (M : M8 (K:=K)) (g k : Fin 2) :
    blockAt (-M) g k= -blockAt M g k := rfl

private theorem at_smul (a : K) (M : M8 (K:=K)) (g k : Fin 2) :
    blockAt (a • M) g k=a • blockAt M g k := rfl

/-- Four-dimensional numerator of the constant donor term. -/
def v0Num (b : GraphBase K) (h g k : Fin 2) : M4 (K:=K) :=
  block (X b) g*(-rawC b h g k)+cg b.physical • rawC b h g k-
    b.A • rawA b h g k

/-- Four-dimensional numerator of the linear donor term. -/
def v1Num (b : GraphBase K) (h g k : Fin 2) : M4 (K:=K) :=
  block (X b) g*rawA b h g k+rawC b h g k

theorem boundaryV0_block (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (hd : (D b.physical 1).det≠0) (hQ : (Q b).det≠0)
    (h g k : Fin 2) (hgk : g≠k) :
    blockAt (boundaryV0 b h) g k=inv (block (Q b) g)*v0Num b h g k := by
  have hv : boundaryV0 b h=inv (Q b)*
      (X b*(-(Bc b h*inv (D b.physical 1)))+
        cg b.physical • (Bc b h*inv (D b.physical 1))-
        b.A • (Ba b h*inv (D b.physical 1))) := by
    simp only [boundaryV0,mul_assoc,Matrix.add_mul,Matrix.sub_mul,
      Matrix.smul_mul,Matrix.neg_mul]
  rw [hv,blockAt_left_even _ _ (even_inv (even_Q b hd) hQ),
    ← block_inv _ (even_Q b hd) hQ]
  simp only [at_sub,at_add,at_smul,
    blockAt_left_even _ _ (even_X b hd),at_neg,
    rawA_exact b u hd h g k hgk,rawC_exact b u hd h g k hgk,v0Num]

theorem boundaryV1_block (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (hd : (D b.physical 1).det≠0) (hQ : (Q b).det≠0)
    (h g k : Fin 2) (hgk : g≠k) :
    blockAt (boundaryV1 b h) g k=inv (block (Q b) g)*v1Num b h g k := by
  have hv : boundaryV1 b h=inv (Q b)*
      (X b*(Ba b h*inv (D b.physical 1))+Bc b h*inv (D b.physical 1)) := by
    simp only [boundaryV1,mul_assoc,Matrix.add_mul]
  rw [hv,blockAt_left_even _ _ (even_inv (even_Q b hd) hQ),
    ← block_inv _ (even_Q b hd) hQ]
  simp only [at_add,blockAt_left_even _ _ (even_X b hd),
    rawA_exact b u hd h g k hgk,rawC_exact b u hd h g k hgk,v1Num]

/-- Exact determinant-cleared physical donor coefficients; no
characteristic-zero vanishing is inferred from modular evaluations. -/
theorem boundaryV_adjugates (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (hd : (D b.physical 1).det≠0) (hQ : (Q b).det≠0)
    (h g k : Fin 2) (hgk : g≠k) :
    (block (Q b) g).det • blockAt (boundaryV0 b h) g k=
      adj4 (block (Q b) g)*v0Num b h g k ∧
    (block (Q b) g).det • blockAt (boundaryV1 b h) g k=
      adj4 (block (Q b) g)*v1Num b h g k := by
  have h := block_det_ne _ (even_Q b hd) hQ g
  constructor
  · rw [boundaryV0_block b u hd hQ _ g k hgk,← Matrix.smul_mul,
      ← adj4_inverse _ h]
  · rw [boundaryV1_block b u hd hQ _ g k hgk,← Matrix.smul_mul,
      ← adj4_inverse _ h]

end
end Brent.Paper2.Nonlinear.Receiving.GraphRemainder
