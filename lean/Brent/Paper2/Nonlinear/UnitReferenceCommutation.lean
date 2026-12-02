import Brent.Paper2.Nonlinear.WeightedReferenceCommutation

/-! A weighted middle factor can be transported through an invertible
new reference even when the scalar weight vanishes. This is the form
needed for moving pencils whose constant determinant is a unit. -/
namespace Brent.Paper2.Nonlinear.UnitReferenceCommutation

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- Rebase a normalized commuting triple through an arbitrary scalar
multiple of an invertible reference. No cancellation of the weight is
used, so the statement also applies to zero or nilpotent weights. -/
theorem rebase_weighted_triple (A B C D Di J : Matrix ι ι R) (q : R)
    (hD : Di * D = 1) (hB : IsUnit B)
    (hBJ : B * J = q • (1 : Matrix ι ι R))
    (hAB : Commute (A * Di) (B * Di))
    (hAC : Commute (A * Di) (C * Di))
    (hBC : Commute (B * Di) (C * Di)) :
    A * J * C = C * J * A := by
  rcases hB with ⟨u, rfl⟩
  let Bi : Matrix ι ι R := ↑u⁻¹
  have hIB : Bi * (u : Matrix ι ι R) = 1 := u.inv_mul
  have hBI : (u : Matrix ι ι R) * Bi = 1 := u.mul_inv
  have hJ : J = q • Bi := by
    calc
      _ = Bi * ((u : Matrix ι ι R) * J) := by
        rw [← mul_assoc, hIB, one_mul]
      _ = _ := by rw [hBJ, Matrix.mul_smul, mul_one]
  have he := WeightedReferenceCommutation.rebase_weighted_triple
    A (u : Matrix ι ι R) C D Di Bi 1 hD isRegular_one
    (by simpa only [one_smul] using hBI)
    (by simpa only [one_smul] using hIB) hAB hAC hBC
  rw [hJ]
  simpa only [Matrix.mul_smul, Matrix.smul_mul] using
    congrArg (fun M : Matrix ι ι R => q • M) he

end Brent.Paper2.Nonlinear.UnitReferenceCommutation
