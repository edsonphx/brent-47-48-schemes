import Brent.Paper2.Nonlinear.MatrixScalarInverse

/-! Commutation through a weighted inverse over a commutative ring.
The scalar weight need only be regular. In particular, this applies to
dual numbers at a nonzero source weight without an independent unit
hypothesis for the moving reference matrix. -/
namespace Brent.Paper2.Nonlinear.WeightedReferenceCommutation

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- Commutation with a reference passes to a weighted right inverse
when multiplication by its scalar weight is injective. -/
theorem commute_weighted_inverse (A B J : Matrix ι ι R) (q : R)
    (hq : IsRegular q) (hAB : Commute A B)
    (hBJ : B * J = q • (1 : Matrix ι ι R)) :
    Commute A J := by
  show A * J = J * A
  apply (MatrixScalarInverse.reference_regular B J q hq hBJ).left
  change B*(A*J)=B*(J*A)
  calc
    _ = (B*A)*J := by rw [mul_assoc]
    _ = (A*B)*J := by rw [hAB.eq]
    _ = A*(B*J) := by rw [mul_assoc]
    _ = q • A := by rw [hBJ,Matrix.mul_smul,mul_one]
    _ = (B*J)*A := by rw [hBJ,Matrix.smul_mul,one_mul]
    _ = _ := by rw [mul_assoc]

/-- Rebase a normalized commuting triple through a moving weighted
right inverse. Only the old common reference is normalized by an inverse;
the new reference is controlled by its proved product and regular weight. -/
theorem rebase_weighted_triple (A B C D Di J : Matrix ι ι R) (q : R)
    (hD : Di * D = 1) (hq : IsRegular q)
    (hBJ : B * J = q • (1 : Matrix ι ι R))
    (hAB : Commute (A * Di) (B * Di))
    (hAC : Commute (A * Di) (C * Di))
    (hBC : Commute (B * Di) (C * Di)) :
    A * J * C = C * J * A := by
  have hBJ' : (B * Di) * (D * J) = q • (1 : Matrix ι ι R) := by
    calc
      _ = B * (Di * D) * J := by simp only [mul_assoc]
      _ = _ := by rw [hD, mul_one, hBJ]
  have ha := commute_weighted_inverse (A * Di) (B * Di) (D * J) q hq hAB hBJ'
  have hc := commute_weighted_inverse (C * Di) (B * Di) (D * J) q hq hBC.symm hBJ'
  have hrecover (M : Matrix ι ι R) : (M * Di) * D = M := by
    rw [mul_assoc, hD, mul_one]
  have hprod (M N : Matrix ι ι R) :
      M * J * N = (M * Di) * (D * J) * (N * Di) * D := by
    calc
      _ = ((M * Di) * D) * J * ((N * Di) * D) := by rw [hrecover, hrecover]
      _ = _ := by simp only [mul_assoc]
  rw [hprod A C, hprod C A]
  calc
    _ = (D * J) * ((A * Di) * (C * Di)) * D := by
      rw [ha.eq]
      simp only [mul_assoc]
    _ = (D * J) * ((C * Di) * (A * Di)) * D := by rw [hAC.eq]
    _ = ((D * J) * (C * Di)) * (A * Di) * D := by simp only [mul_assoc]
    _ = _ := by rw [← hc.eq]

end Brent.Paper2.Nonlinear.WeightedReferenceCommutation
