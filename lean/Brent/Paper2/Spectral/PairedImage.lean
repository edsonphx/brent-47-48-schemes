import Brent.Paper2.Spectral.PairedFrames

/-! Image equality, not just equality of annihilators, for the split
first-mode flattening. Over a field this is equality of column spaces
and hence of their ranks. The actual splitting works over any ring. -/
namespace Brent.Paper2.Spectral.PairedFrames

variable {R I J : Type*} [CommRing R] [Fintype I] [DecidableEq I]

theorem flatten_image_eq (A : Matrix J I R) (B C L D : Matrix I I R)
    (hB : L*B=1) (hC : C*D=1) :
    Set.range (flatten A B C).mulVec = Set.range A.mulVec := by
  ext v
  constructor
  · rintro ⟨w,rfl⟩
    refine ⟨(pairRows B C).mulVec w,?_⟩
    rw [← Matrix.mulVec_mulVec]
    rfl
  · rintro ⟨w,rfl⟩
    refine ⟨(pairDual L D).mulVec w,?_⟩
    rw [← Matrix.mulVec_mulVec,recover_factor_matrix A B C L D hB hC]

end Brent.Paper2.Spectral.PairedFrames
