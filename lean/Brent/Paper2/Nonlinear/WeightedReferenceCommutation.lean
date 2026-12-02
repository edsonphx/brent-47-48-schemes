import Brent.Paper2.Nonlinear.CofactorCommutation

/-! Commutation through a weighted inverse over a commutative ring.
The scalar weight need only be regular. In particular, this applies to
dual numbers at a nonzero source weight without an independent unit
hypothesis for the moving reference matrix. -/
namespace Brent.Paper2.Nonlinear.WeightedReferenceCommutation

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- Commutation with a reference passes to any two-sided weighted
inverse when multiplication by its scalar weight is injective. -/
theorem commute_weighted_inverse (A B J : Matrix ι ι R) (q : R)
    (hq : IsRegular q) (hAB : Commute A B)
    (hBJ : B * J = q • (1 : Matrix ι ι R))
    (hJB : J * B = q • (1 : Matrix ι ι R)) :
    Commute A J := by
  have hclear : q • (A * J) = q • (J * A) := by
    calc
      _ = (J * B) * A * J := by
        rw [hJB, Matrix.smul_mul, one_mul, Matrix.smul_mul]
      _ = J * (B * A) * J := by simp only [mul_assoc]
      _ = J * (A * B) * J := by rw [hAB.eq]
      _ = J * A * (B * J) := by simp only [mul_assoc]
      _ = _ := by rw [hBJ, Matrix.mul_smul, mul_one]
  show A * J = J * A
  apply Matrix.ext
  intro i j
  apply hq.left
  exact congrFun (congrFun hclear i) j

/-- Rebase a normalized commuting triple through a moving weighted
inverse. Only the old common reference is normalized by an inverse;
the new reference is controlled by its proved two-sided product and
the regular scalar weight. -/
theorem rebase_weighted_triple (A B C D Di J : Matrix ι ι R) (q : R)
    (hD : Di * D = 1) (hq : IsRegular q)
    (hBJ : B * J = q • (1 : Matrix ι ι R))
    (hJB : J * B = q • (1 : Matrix ι ι R))
    (hAB : Commute (A * Di) (B * Di))
    (hAC : Commute (A * Di) (C * Di))
    (hBC : Commute (B * Di) (C * Di)) :
    A * J * C = C * J * A := by
  have hDr : D * Di = 1 := mul_eq_one_comm.mp hD
  have hBJ' : (B * Di) * (D * J) = q • (1 : Matrix ι ι R) := by
    calc
      _ = B * (Di * D) * J := by simp only [mul_assoc]
      _ = _ := by rw [hD, mul_one, hBJ]
  have hJB' : (D * J) * (B * Di) = q • (1 : Matrix ι ι R) := by
    calc
      _ = D * (J * B) * Di := by simp only [mul_assoc]
      _ = _ := by rw [hJB, Matrix.mul_smul, mul_one, Matrix.smul_mul, hDr]
  have ha := commute_weighted_inverse (A * Di) (B * Di) (D * J) q hq hAB hBJ' hJB'
  have hc := commute_weighted_inverse (C * Di) (B * Di) (D * J) q hq hBC.symm hBJ' hJB'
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
